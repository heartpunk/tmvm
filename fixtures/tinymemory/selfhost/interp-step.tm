# TinyMemory self-host one-step interpreter: Stage 4 LB/SB slice.
#
# Host memory layout follows SelfHost.Layout:
#   encoded guest state base: 16384
#   status byte:             16384
#   pc bytes:                16388..16391
#   guest RAM backing base:  32768
#
# This executable slice handles terminal guests, pc alignment/domain, opcode
# fetch, HALT, invalid opcode, ADDI/ADD/LB/SB, SLLI/SRLI/SRAI, and MUL
# ordinary-opcode paths. All active opcodes have concrete handlers.

# x1 := stateBase = 16384
LI x1, 64
SLLI x1, x1, 8      # 16384

# Terminal guests return unchanged. Running status is encoded as 0.
LB x2, 0(x1)        # guest status
BEQ x2, x0, running_guest
HALT

running_guest:
# Load low pc byte and check divisibility by 4. The loop checks all residues
# 0..3 before subtracting 4, so misaligned values exit as soon as their residue
# is exposed.
LB x2, 4(x1)        # pc byte 0

align_loop:
BEQ x2, x0, aligned_low_byte
LI x4, 1
BEQ x2, x4, misaligned_pc
LI x4, 2
BEQ x2, x4, misaligned_pc
LI x4, 3
BEQ x2, x4, misaligned_pc
ADDI x2, x2, -4
JMP align_loop

misaligned_pc:
LI x4, 18           # stuck(.misalignedPc)
SB x4, 0(x1)
HALT

aligned_low_byte:
# Reload pc bytes because the alignment loop consumed x2 and x4.
LB x2, 4(x1)        # pc byte 0
LB x3, 5(x1)        # pc byte 1
LB x4, 6(x1)        # pc byte 2
BEQ x4, x0, pc2_ok
JMP fetch_oob

pc2_ok:
LB x4, 7(x1)        # pc byte 3
BEQ x4, x0, pc3_ok
JMP fetch_oob

pc3_ok:
# ramSize is 1024, so byte1 must be 0,1,2,3 after byte2/byte3 are zero.
BEQ x3, x0, pc_in_domain
LI x4, 1
BEQ x3, x4, pc_in_domain
LI x4, 2
BEQ x3, x4, pc_in_domain
LI x4, 3
BEQ x3, x4, pc_in_domain
JMP fetch_oob

fetch_oob:
LI x4, 20           # stuck(.outOfBounds)
SB x4, 0(x1)
HALT

pc_in_domain:
# x5 := ramBase = 32768
LI x5, 64
SLLI x5, x5, 9      # 32768

# x6 := 256
LI x6, 64
ADD x6, x6, x6      # 128
ADD x6, x6, x6      # 256

# x4 := pc byte1 * 256; x3 is the byte1 counter.
ADD x4, x0, x0
pc1_scale_loop:
BEQ x3, x0, pc_addr_ready
ADD x4, x4, x6
ADDI x3, x3, -1
JMP pc1_scale_loop

pc_addr_ready:
ADD x5, x5, x4      # ramBase + byte1*256
ADD x5, x5, x2      # ramBase + guest pc
LB x7, 0(x5)        # guest opcode byte

# Opcode dispatch. HALT, LB, and invalid opcode are handled here. The other
# ordinary opcode paths jump through nearby GOTO stubs so later long handlers do
# not depend on BEQ's signed-8-byte displacement range.
BEQ x7, x0, goto_halt
LI x4, 1
BEQ x7, x4, goto_addi
LI x4, 2
BEQ x7, x4, goto_add
LI x4, 3
BEQ x7, x4, goto_lb
LI x4, 4
BEQ x7, x4, goto_sb
LI x4, 5
BEQ x7, x4, goto_beq
LI x4, 6
BEQ x7, x4, goto_goto
LI x4, 7
BEQ x7, x4, goto_slli
LI x4, 8
BEQ x7, x4, goto_srli
LI x4, 9
BEQ x7, x4, goto_srai
LI x4, 10
BEQ x7, x4, goto_mul
GOTO invalid_opcode

goto_halt:
GOTO guest_halt

goto_addi:
GOTO handle_addi

goto_add:
GOTO handle_add

goto_lb:
GOTO handle_lb

goto_sb:
GOTO handle_sb

goto_beq:
GOTO handle_beq

goto_goto:
GOTO handle_goto

goto_slli:
GOTO handle_slli

goto_srli:
GOTO handle_srli

goto_srai:
GOTO handle_srai

goto_mul:
GOTO handle_mul

guest_halt:
LI x4, 1            # halted
SB x4, 0(x1)
HALT

invalid_opcode:
LI x4, 16           # stuck(.invalidOpcode)
SB x4, 0(x1)
HALT

handle_addi:
# Decode ADDI fields: [ADDI, rd, rs1, imm8]. x5 still points at the guest
# instruction in encoded guest RAM.
LB x2, 1(x5)        # rd
LB x3, 2(x5)        # rs1
LB x4, 3(x5)        # signed imm8 byte

# Validate rd < 8. Invalid register wins before any architectural update.
ADD x6, x2, x0
LI x7, 8
addi_rd_check_loop:
BEQ x7, x0, addi_invalid_register_rd
BEQ x6, x0, addi_rd_valid
ADDI x6, x6, -1
ADDI x7, x7, -1
GOTO addi_rd_check_loop

addi_invalid_register_rd:
LI x4, 17           # stuck(.invalidRegister)
SB x4, 0(x1)
HALT

addi_rd_valid:
# Validate rs1 < 8.
ADD x6, x3, x0
LI x7, 8
addi_rs1_check_loop:
BEQ x7, x0, addi_invalid_register_rs1
BEQ x6, x0, addi_rs1_valid
ADDI x6, x6, -1
ADDI x7, x7, -1
GOTO addi_rs1_check_loop

addi_invalid_register_rs1:
LI x4, 17           # stuck(.invalidRegister)
SB x4, 0(x1)
HALT

addi_rs1_valid:
# Writes to x0 are discarded after all register fields have been validated.
BEQ x2, x0, addi_goto_advance_pc
GOTO addi_prepare_rs1

addi_goto_advance_pc:
GOTO addi_advance_pc

addi_prepare_rs1:
# Convert rs1 from an index to either 0 (x0) or the host address of byte0.
BEQ x3, x0, addi_rs1_base_ready
ADDI x3, x3, -1
ADD x3, x3, x3
ADD x3, x3, x3
ADD x3, x3, x1
ADDI x3, x3, 8
addi_rs1_base_ready:

# Route on the imm8 sign bit. x4 keeps the low imm byte for byte0.
ADD x6, x4, x0
LI x7, 64
ADD x7, x7, x7      # 128
addi_imm_sign_loop:
BEQ x7, x0, addi_goto_imm_negative
BEQ x6, x0, addi_imm_positive
ADDI x6, x6, -1
ADDI x7, x7, -1
GOTO addi_imm_sign_loop

addi_goto_imm_negative:
GOTO addi_imm_negative

addi_imm_positive:
ADD x7, x0, x0      # carry in
BEQ x3, x0, addi_pos_b0_src_zero
LB x5, 0(x3)
GOTO addi_pos_b0_src_ready
addi_pos_b0_src_zero:
ADD x5, x0, x0
addi_pos_b0_src_ready:
ADD x6, x4, x0      # imm low byte
ADD x5, x5, x6
ADD x5, x5, x7
ADD x6, x0, x0      # candidate low byte
LI x7, 64
ADD x7, x7, x7      # 128
ADD x7, x7, x7      # 256
addi_pos_b0_carry_loop:
BEQ x7, x0, addi_pos_b0_has_carry
BEQ x5, x6, addi_pos_b0_no_carry
ADDI x6, x6, 1
ADDI x7, x7, -1
GOTO addi_pos_b0_carry_loop
addi_pos_b0_has_carry:
ADDI x7, x0, -1     # 0xffffffff
ADD x7, x7, x7      # -2
ADD x7, x7, x7      # -4
ADD x7, x7, x7      # -8
ADD x7, x7, x7      # -16
ADD x7, x7, x7      # -32
ADD x7, x7, x7      # -64
ADD x7, x7, x7      # -128
ADD x7, x7, x7      # -256
ADD x5, x5, x7
LI x7, 1
GOTO addi_pos_b0_carry_done
addi_pos_b0_no_carry:
ADD x7, x0, x0
addi_pos_b0_carry_done:
# Store result byte to rd.
ADD x6, x2, x0
ADDI x6, x6, -1
ADD x6, x6, x6
ADD x6, x6, x6
ADD x6, x6, x1
ADDI x6, x6, 8
SB x5, 0(x6)
BEQ x3, x0, addi_pos_b1_src_zero
LB x5, 1(x3)
GOTO addi_pos_b1_src_ready
addi_pos_b1_src_zero:
ADD x5, x0, x0
addi_pos_b1_src_ready:
ADD x6, x0, x0      # positive sign-extension byte
ADD x5, x5, x6
ADD x5, x5, x7
ADD x6, x0, x0      # candidate low byte
LI x7, 64
ADD x7, x7, x7      # 128
ADD x7, x7, x7      # 256
addi_pos_b1_carry_loop:
BEQ x7, x0, addi_pos_b1_has_carry
BEQ x5, x6, addi_pos_b1_no_carry
ADDI x6, x6, 1
ADDI x7, x7, -1
GOTO addi_pos_b1_carry_loop
addi_pos_b1_has_carry:
ADDI x7, x0, -1     # 0xffffffff
ADD x7, x7, x7      # -2
ADD x7, x7, x7      # -4
ADD x7, x7, x7      # -8
ADD x7, x7, x7      # -16
ADD x7, x7, x7      # -32
ADD x7, x7, x7      # -64
ADD x7, x7, x7      # -128
ADD x7, x7, x7      # -256
ADD x5, x5, x7
LI x7, 1
GOTO addi_pos_b1_carry_done
addi_pos_b1_no_carry:
ADD x7, x0, x0
addi_pos_b1_carry_done:
# Store result byte to rd.
ADD x6, x2, x0
ADDI x6, x6, -1
ADD x6, x6, x6
ADD x6, x6, x6
ADD x6, x6, x1
ADDI x6, x6, 9
SB x5, 0(x6)
BEQ x3, x0, addi_pos_b2_src_zero
LB x5, 2(x3)
GOTO addi_pos_b2_src_ready
addi_pos_b2_src_zero:
ADD x5, x0, x0
addi_pos_b2_src_ready:
ADD x6, x0, x0      # positive sign-extension byte
ADD x5, x5, x6
ADD x5, x5, x7
ADD x6, x0, x0      # candidate low byte
LI x7, 64
ADD x7, x7, x7      # 128
ADD x7, x7, x7      # 256
addi_pos_b2_carry_loop:
BEQ x7, x0, addi_pos_b2_has_carry
BEQ x5, x6, addi_pos_b2_no_carry
ADDI x6, x6, 1
ADDI x7, x7, -1
GOTO addi_pos_b2_carry_loop
addi_pos_b2_has_carry:
ADDI x7, x0, -1     # 0xffffffff
ADD x7, x7, x7      # -2
ADD x7, x7, x7      # -4
ADD x7, x7, x7      # -8
ADD x7, x7, x7      # -16
ADD x7, x7, x7      # -32
ADD x7, x7, x7      # -64
ADD x7, x7, x7      # -128
ADD x7, x7, x7      # -256
ADD x5, x5, x7
LI x7, 1
GOTO addi_pos_b2_carry_done
addi_pos_b2_no_carry:
ADD x7, x0, x0
addi_pos_b2_carry_done:
# Store result byte to rd.
ADD x6, x2, x0
ADDI x6, x6, -1
ADD x6, x6, x6
ADD x6, x6, x6
ADD x6, x6, x1
ADDI x6, x6, 10
SB x5, 0(x6)
BEQ x3, x0, addi_pos_b3_src_zero
LB x5, 3(x3)
GOTO addi_pos_b3_src_ready
addi_pos_b3_src_zero:
ADD x5, x0, x0
addi_pos_b3_src_ready:
ADD x6, x0, x0      # positive sign-extension byte
ADD x5, x5, x6
ADD x5, x5, x7
ADD x6, x0, x0      # candidate low byte
LI x7, 64
ADD x7, x7, x7      # 128
ADD x7, x7, x7      # 256
addi_pos_b3_carry_loop:
BEQ x7, x0, addi_pos_b3_has_carry
BEQ x5, x6, addi_pos_b3_no_carry
ADDI x6, x6, 1
ADDI x7, x7, -1
GOTO addi_pos_b3_carry_loop
addi_pos_b3_has_carry:
ADDI x7, x0, -1     # 0xffffffff
ADD x7, x7, x7      # -2
ADD x7, x7, x7      # -4
ADD x7, x7, x7      # -8
ADD x7, x7, x7      # -16
ADD x7, x7, x7      # -32
ADD x7, x7, x7      # -64
ADD x7, x7, x7      # -128
ADD x7, x7, x7      # -256
ADD x5, x5, x7
LI x7, 1
GOTO addi_pos_b3_carry_done
addi_pos_b3_no_carry:
ADD x7, x0, x0
addi_pos_b3_carry_done:
# Store result byte to rd.
ADD x6, x2, x0
ADDI x6, x6, -1
ADD x6, x6, x6
ADD x6, x6, x6
ADD x6, x6, x1
ADDI x6, x6, 11
SB x5, 0(x6)
GOTO addi_advance_pc

addi_imm_negative:
ADD x7, x0, x0      # carry in
BEQ x3, x0, addi_neg_b0_src_zero
LB x5, 0(x3)
GOTO addi_neg_b0_src_ready
addi_neg_b0_src_zero:
ADD x5, x0, x0
addi_neg_b0_src_ready:
ADD x6, x4, x0      # imm low byte
ADD x5, x5, x6
ADD x5, x5, x7
ADD x6, x0, x0      # candidate low byte
LI x7, 64
ADD x7, x7, x7      # 128
ADD x7, x7, x7      # 256
addi_neg_b0_carry_loop:
BEQ x7, x0, addi_neg_b0_has_carry
BEQ x5, x6, addi_neg_b0_no_carry
ADDI x6, x6, 1
ADDI x7, x7, -1
GOTO addi_neg_b0_carry_loop
addi_neg_b0_has_carry:
ADDI x7, x0, -1     # 0xffffffff
ADD x7, x7, x7      # -2
ADD x7, x7, x7      # -4
ADD x7, x7, x7      # -8
ADD x7, x7, x7      # -16
ADD x7, x7, x7      # -32
ADD x7, x7, x7      # -64
ADD x7, x7, x7      # -128
ADD x7, x7, x7      # -256
ADD x5, x5, x7
LI x7, 1
GOTO addi_neg_b0_carry_done
addi_neg_b0_no_carry:
ADD x7, x0, x0
addi_neg_b0_carry_done:
# Store result byte to rd.
ADD x6, x2, x0
ADDI x6, x6, -1
ADD x6, x6, x6
ADD x6, x6, x6
ADD x6, x6, x1
ADDI x6, x6, 8
SB x5, 0(x6)
BEQ x3, x0, addi_neg_b1_src_zero
LB x5, 1(x3)
GOTO addi_neg_b1_src_ready
addi_neg_b1_src_zero:
ADD x5, x0, x0
addi_neg_b1_src_ready:
LI x6, 64
ADD x6, x6, x6      # 128
ADD x6, x6, x6      # 256
ADDI x6, x6, -1     # 255
ADD x5, x5, x6
ADD x5, x5, x7
ADD x6, x0, x0      # candidate low byte
LI x7, 64
ADD x7, x7, x7      # 128
ADD x7, x7, x7      # 256
addi_neg_b1_carry_loop:
BEQ x7, x0, addi_neg_b1_has_carry
BEQ x5, x6, addi_neg_b1_no_carry
ADDI x6, x6, 1
ADDI x7, x7, -1
GOTO addi_neg_b1_carry_loop
addi_neg_b1_has_carry:
ADDI x7, x0, -1     # 0xffffffff
ADD x7, x7, x7      # -2
ADD x7, x7, x7      # -4
ADD x7, x7, x7      # -8
ADD x7, x7, x7      # -16
ADD x7, x7, x7      # -32
ADD x7, x7, x7      # -64
ADD x7, x7, x7      # -128
ADD x7, x7, x7      # -256
ADD x5, x5, x7
LI x7, 1
GOTO addi_neg_b1_carry_done
addi_neg_b1_no_carry:
ADD x7, x0, x0
addi_neg_b1_carry_done:
# Store result byte to rd.
ADD x6, x2, x0
ADDI x6, x6, -1
ADD x6, x6, x6
ADD x6, x6, x6
ADD x6, x6, x1
ADDI x6, x6, 9
SB x5, 0(x6)
BEQ x3, x0, addi_neg_b2_src_zero
LB x5, 2(x3)
GOTO addi_neg_b2_src_ready
addi_neg_b2_src_zero:
ADD x5, x0, x0
addi_neg_b2_src_ready:
LI x6, 64
ADD x6, x6, x6      # 128
ADD x6, x6, x6      # 256
ADDI x6, x6, -1     # 255
ADD x5, x5, x6
ADD x5, x5, x7
ADD x6, x0, x0      # candidate low byte
LI x7, 64
ADD x7, x7, x7      # 128
ADD x7, x7, x7      # 256
addi_neg_b2_carry_loop:
BEQ x7, x0, addi_neg_b2_has_carry
BEQ x5, x6, addi_neg_b2_no_carry
ADDI x6, x6, 1
ADDI x7, x7, -1
GOTO addi_neg_b2_carry_loop
addi_neg_b2_has_carry:
ADDI x7, x0, -1     # 0xffffffff
ADD x7, x7, x7      # -2
ADD x7, x7, x7      # -4
ADD x7, x7, x7      # -8
ADD x7, x7, x7      # -16
ADD x7, x7, x7      # -32
ADD x7, x7, x7      # -64
ADD x7, x7, x7      # -128
ADD x7, x7, x7      # -256
ADD x5, x5, x7
LI x7, 1
GOTO addi_neg_b2_carry_done
addi_neg_b2_no_carry:
ADD x7, x0, x0
addi_neg_b2_carry_done:
# Store result byte to rd.
ADD x6, x2, x0
ADDI x6, x6, -1
ADD x6, x6, x6
ADD x6, x6, x6
ADD x6, x6, x1
ADDI x6, x6, 10
SB x5, 0(x6)
BEQ x3, x0, addi_neg_b3_src_zero
LB x5, 3(x3)
GOTO addi_neg_b3_src_ready
addi_neg_b3_src_zero:
ADD x5, x0, x0
addi_neg_b3_src_ready:
LI x6, 64
ADD x6, x6, x6      # 128
ADD x6, x6, x6      # 256
ADDI x6, x6, -1     # 255
ADD x5, x5, x6
ADD x5, x5, x7
ADD x6, x0, x0      # candidate low byte
LI x7, 64
ADD x7, x7, x7      # 128
ADD x7, x7, x7      # 256
addi_neg_b3_carry_loop:
BEQ x7, x0, addi_neg_b3_has_carry
BEQ x5, x6, addi_neg_b3_no_carry
ADDI x6, x6, 1
ADDI x7, x7, -1
GOTO addi_neg_b3_carry_loop
addi_neg_b3_has_carry:
ADDI x7, x0, -1     # 0xffffffff
ADD x7, x7, x7      # -2
ADD x7, x7, x7      # -4
ADD x7, x7, x7      # -8
ADD x7, x7, x7      # -16
ADD x7, x7, x7      # -32
ADD x7, x7, x7      # -64
ADD x7, x7, x7      # -128
ADD x7, x7, x7      # -256
ADD x5, x5, x7
LI x7, 1
GOTO addi_neg_b3_carry_done
addi_neg_b3_no_carry:
ADD x7, x0, x0
addi_neg_b3_carry_done:
# Store result byte to rd.
ADD x6, x2, x0
ADDI x6, x6, -1
ADD x6, x6, x6
ADD x6, x6, x6
ADD x6, x6, x1
ADDI x6, x6, 11
SB x5, 0(x6)
addi_advance_pc:
# Fallthrough pc := pc + 4. The pre-dispatch fetch-domain check ensures pc is
# aligned and <= 1020, so only byte0 carry into byte1 is possible.
LB x2, 4(x1)
LI x3, 64
ADD x3, x3, x3      # 128
ADD x3, x3, x3      # 256
ADDI x3, x3, -4     # 252
BEQ x2, x3, addi_pc_low_carry
ADDI x2, x2, 4
SB x2, 4(x1)
HALT
addi_pc_low_carry:
SB x0, 4(x1)
LB x2, 5(x1)
ADDI x2, x2, 1
SB x2, 5(x1)
HALT

handle_add:
# Decode ADD fields: [ADD, rd, rs1, rs2]. x5 still points at the guest
# instruction in encoded guest RAM.
LB x2, 1(x5)        # rd
LB x3, 2(x5)        # rs1
LB x4, 3(x5)        # rs2

# Validate rd < 8. Invalid register wins before any architectural update.
ADD x6, x2, x0
LI x7, 8
add_rd_check_loop:
BEQ x7, x0, add_goto_invalid_register_rd
BEQ x6, x0, add_rd_valid
ADDI x6, x6, -1
ADDI x7, x7, -1
GOTO add_rd_check_loop

add_goto_invalid_register_rd:
GOTO add_invalid_register

add_rd_valid:
# Validate rs1 < 8.
ADD x6, x3, x0
LI x7, 8
add_rs1_check_loop:
BEQ x7, x0, add_goto_invalid_register_rs1
BEQ x6, x0, add_rs1_valid
ADDI x6, x6, -1
ADDI x7, x7, -1
GOTO add_rs1_check_loop

add_goto_invalid_register_rs1:
GOTO add_invalid_register

add_rs1_valid:
# Validate rs2 < 8.
ADD x6, x4, x0
LI x7, 8
add_rs2_check_loop:
BEQ x7, x0, add_goto_invalid_register_rs2
BEQ x6, x0, add_rs2_valid
ADDI x6, x6, -1
ADDI x7, x7, -1
GOTO add_rs2_check_loop

add_goto_invalid_register_rs2:
GOTO add_invalid_register

add_rs2_valid:
# Writes to x0 are discarded after all register fields have been validated.
BEQ x2, x0, add_goto_advance_pc
GOTO add_prepare_rs1

add_invalid_register:
LI x4, 17           # stuck(.invalidRegister)
SB x4, 0(x1)
HALT

add_goto_advance_pc:
GOTO shift_advance_pc

add_prepare_rs1:
# Read guest rs1 into x5 as a 32-bit host word. x0 is implicit zero.
BEQ x3, x0, add_rs1_zero
ADDI x3, x3, -1
ADD x3, x3, x3
ADD x3, x3, x3
ADD x3, x3, x1
ADDI x3, x3, 8
LB x5, 0(x3)
LB x6, 1(x3)
SLLI x6, x6, 8
ADD x5, x5, x6
LB x6, 2(x3)
SLLI x6, x6, 16
ADD x5, x5, x6
LB x6, 3(x3)
SLLI x6, x6, 24
ADD x5, x5, x6
GOTO add_prepare_rs2

add_rs1_zero:
ADD x5, x0, x0

add_prepare_rs2:
# Read guest rs2 into x6 as a 32-bit host word. x0 is implicit zero.
BEQ x4, x0, add_rs2_zero
ADDI x4, x4, -1
ADD x4, x4, x4
ADD x4, x4, x4
ADD x4, x4, x1
ADDI x4, x4, 8
LB x6, 0(x4)
LB x7, 1(x4)
SLLI x7, x7, 8
ADD x6, x6, x7
LB x7, 2(x4)
SLLI x7, x7, 16
ADD x6, x6, x7
LB x7, 3(x4)
SLLI x7, x7, 24
ADD x6, x6, x7
GOTO add_sources_ready

add_rs2_zero:
ADD x6, x0, x0

add_sources_ready:
# Host ADD implements guest ADD exactly for the same 32-bit ISA.
ADD x5, x5, x6

# Write the little-endian 32-bit result to rd. rd is known nonzero here.
ADDI x2, x2, -1
ADD x2, x2, x2
ADD x2, x2, x2
ADD x2, x2, x1
ADDI x2, x2, 8
SB x5, 0(x2)
SRLI x6, x5, 8
SB x6, 1(x2)
SRLI x6, x5, 16
SB x6, 2(x2)
SRLI x6, x5, 24
SB x6, 3(x2)
GOTO shift_advance_pc


handle_beq:
# Decode BEQ fields: [BEQ, rs1, rs2, off8]. x5 still points at the guest
# instruction in encoded guest RAM.
LB x2, 1(x5)        # rs1
LB x3, 2(x5)        # rs2
LB x4, 3(x5)        # signed displacement byte

# Validate rs1 < 8 before rs2 and before any architectural update.
ADD x6, x2, x0
LI x7, 8
beq_rs1_check_loop:
BEQ x7, x0, beq_goto_invalid_register_rs1
BEQ x6, x0, beq_rs1_valid
ADDI x6, x6, -1
ADDI x7, x7, -1
GOTO beq_rs1_check_loop

beq_goto_invalid_register_rs1:
GOTO beq_invalid_register

beq_rs1_valid:
# Validate rs2 < 8.
ADD x6, x3, x0
LI x7, 8
beq_rs2_check_loop:
BEQ x7, x0, beq_goto_invalid_register_rs2
BEQ x6, x0, beq_rs2_valid
ADDI x6, x6, -1
ADDI x7, x7, -1
GOTO beq_rs2_check_loop

beq_goto_invalid_register_rs2:
GOTO beq_invalid_register

beq_invalid_register:
LI x4, 17           # stuck(.invalidRegister)
SB x4, 0(x1)
HALT

beq_rs2_valid:
# Read guest rs1 into x5 as a 32-bit host word. x0 is implicit zero.
BEQ x2, x0, beq_rs1_zero
ADDI x2, x2, -1
ADD x2, x2, x2
ADD x2, x2, x2
ADD x2, x2, x1
ADDI x2, x2, 8
LB x5, 0(x2)
LB x6, 1(x2)
SLLI x6, x6, 8
ADD x5, x5, x6
LB x6, 2(x2)
SLLI x6, x6, 16
ADD x5, x5, x6
LB x6, 3(x2)
SLLI x6, x6, 24
ADD x5, x5, x6
GOTO beq_prepare_rs2

beq_rs1_zero:
ADD x5, x0, x0

beq_prepare_rs2:
# Read guest rs2 into x6 as a 32-bit host word. x0 is implicit zero.
BEQ x3, x0, beq_rs2_zero
ADDI x3, x3, -1
ADD x3, x3, x3
ADD x3, x3, x3
ADD x3, x3, x1
ADDI x3, x3, 8
LB x6, 0(x3)
LB x7, 1(x3)
SLLI x7, x7, 8
ADD x6, x6, x7
LB x7, 2(x3)
SLLI x7, x7, 16
ADD x6, x6, x7
LB x7, 3(x3)
SLLI x7, x7, 24
ADD x6, x6, x7
GOTO beq_sources_ready

beq_rs2_zero:
ADD x6, x0, x0

beq_sources_ready:
# A not-taken BEQ ignores target alignment and takes the ordinary fallthrough.
BEQ x5, x6, beq_taken
GOTO shift_advance_pc

beq_taken:
# Sign-extend off8 and add it to the current guest pc modulo 2^32.
SLLI x4, x4, 24
SRAI x4, x4, 24
LB x2, 4(x1)
LB x3, 5(x1)
SLLI x3, x3, 8
ADD x2, x2, x3
LB x3, 6(x1)
SLLI x3, x3, 16
ADD x2, x2, x3
LB x3, 7(x1)
SLLI x3, x3, 24
ADD x2, x2, x3
ADD x2, x2, x4      # target pc

SRLI x3, x2, 2
SLLI x3, x3, 2
BEQ x2, x3, beq_target_aligned

LI x4, 19           # stuck(.misalignedTarget)
SB x4, 0(x1)
HALT

beq_target_aligned:
# GOTO's aligned writeback installs x2 without a target-domain check.
GOTO goto_target_aligned

handle_goto:
# Decode GOTO fields: [GOTO, off0, off1, off2]. x5 still points at the guest
# instruction in encoded guest RAM. Assemble and sign-extend the little-endian
# 24-bit displacement.
LB x2, 1(x5)        # displacement byte 0
LB x3, 2(x5)        # displacement byte 1
SLLI x3, x3, 8
ADD x2, x2, x3
LB x3, 3(x5)        # displacement byte 2
SLLI x3, x3, 16
ADD x2, x2, x3
SLLI x2, x2, 8
SRAI x2, x2, 8      # sign-extend 24 bits to 32 bits

# Read the current guest pc and add the signed displacement modulo 2^32.
LB x3, 4(x1)
LB x4, 5(x1)
SLLI x4, x4, 8
ADD x3, x3, x4
LB x4, 6(x1)
SLLI x4, x4, 16
ADD x3, x3, x4
LB x4, 7(x1)
SLLI x4, x4, 24
ADD x3, x3, x4
ADD x2, x2, x3      # target pc

# Target alignment is the only current-step target check. Reconstructing the
# target after a logical right/left shift clears its low two bits.
SRLI x3, x2, 2
SLLI x3, x3, 2
BEQ x2, x3, goto_target_aligned

LI x4, 19           # stuck(.misalignedTarget)
SB x4, 0(x1)
HALT

goto_target_aligned:
# Install the aligned target even when it is outside the guest RAM domain. A
# later interpreter invocation performs the next fetch-domain check.
SB x2, 4(x1)
SRLI x3, x2, 8
SB x3, 5(x1)
SRLI x3, x2, 16
SB x3, 6(x1)
SRLI x3, x2, 24
SB x3, 7(x1)
HALT

handle_slli:
# Decode SLLI fields: [SLLI, rd, rs1, shamt8]. x5 still points at the guest
# instruction in encoded guest RAM.
LB x2, 1(x5)        # rd
LB x3, 2(x5)        # rs1
LB x4, 3(x5)        # raw shift payload byte

# Validate rd < 8. Invalid register wins before any architectural update.
ADD x6, x2, x0
LI x7, 8
slli_rd_check_loop:
BEQ x7, x0, slli_invalid_register_rd
BEQ x6, x0, slli_rd_valid
ADDI x6, x6, -1
ADDI x7, x7, -1
GOTO slli_rd_check_loop

slli_invalid_register_rd:
LI x4, 17           # stuck(.invalidRegister)
SB x4, 0(x1)
HALT

slli_rd_valid:
# Validate rs1 < 8. The shift payload byte is raw and is never invalid.
ADD x6, x3, x0
LI x7, 8
slli_rs1_check_loop:
BEQ x7, x0, slli_invalid_register_rs1
BEQ x6, x0, slli_rs1_valid
ADDI x6, x6, -1
ADDI x7, x7, -1
GOTO slli_rs1_check_loop

slli_invalid_register_rs1:
LI x4, 17           # stuck(.invalidRegister)
SB x4, 0(x1)
HALT

slli_rs1_valid:
# Writes to x0 are discarded after all register fields have been validated.
BEQ x2, x0, slli_goto_advance_pc
GOTO slli_normalize_shamt

slli_goto_advance_pc:
GOTO shift_advance_pc

slli_normalize_shamt:
# Normalize raw shamt8 to shamt5 by repeated subtraction of 32. The ordering
# makes payload 32 normalize to 0 rather than remain a distinct shift count.
shift_norm_outer:
ADD x6, x4, x0
LI x7, 32
shift_norm_scan:
BEQ x7, x0, shift_norm_sub32
BEQ x6, x0, shift_norm_done
ADDI x6, x6, -1
ADDI x7, x7, -1
GOTO shift_norm_scan

shift_norm_sub32:
ADDI x4, x4, -32
GOTO shift_norm_outer

shift_norm_done:
# Read guest rs1 into x5 as a 32-bit host word. x0 is implicit zero; x1..x7
# are encoded as little-endian slots at stateBase+8+(idx-1)*4.
BEQ x3, x0, shift_rs1_zero
ADDI x3, x3, -1
ADD x3, x3, x3
ADD x3, x3, x3
ADD x3, x3, x1
ADDI x3, x3, 8
LB x5, 0(x3)
LB x6, 1(x3)
SLLI x6, x6, 8
ADD x5, x5, x6
LB x6, 2(x3)
SLLI x6, x6, 16
ADD x5, x5, x6
LB x6, 3(x3)
SLLI x6, x6, 24
ADD x5, x5, x6
GOTO shift_source_ready

shift_rs1_zero:
ADD x5, x0, x0

shift_source_ready:
ADD x7, x0, x0      # mode 0 = SLLI
GOTO shift_apply_loop

handle_srli:
# Decode SRLI fields: [SRLI, rd, rs1, shamt8]. x5 still points at the guest
# instruction in encoded guest RAM.
LB x2, 1(x5)        # rd
LB x3, 2(x5)        # rs1
LB x4, 3(x5)        # raw shift payload byte

# Validate rd < 8. Invalid register wins before any architectural update.
ADD x6, x2, x0
LI x7, 8
srli_rd_check_loop:
BEQ x7, x0, srli_invalid_register_rd
BEQ x6, x0, srli_rd_valid
ADDI x6, x6, -1
ADDI x7, x7, -1
GOTO srli_rd_check_loop

srli_invalid_register_rd:
LI x4, 17           # stuck(.invalidRegister)
SB x4, 0(x1)
HALT

srli_rd_valid:
# Validate rs1 < 8. The shift payload byte is raw and is never invalid.
ADD x6, x3, x0
LI x7, 8
srli_rs1_check_loop:
BEQ x7, x0, srli_invalid_register_rs1
BEQ x6, x0, srli_rs1_valid
ADDI x6, x6, -1
ADDI x7, x7, -1
GOTO srli_rs1_check_loop

srli_invalid_register_rs1:
LI x4, 17           # stuck(.invalidRegister)
SB x4, 0(x1)
HALT

srli_rs1_valid:
# Writes to x0 are discarded after all register fields have been validated.
BEQ x2, x0, srli_goto_advance_pc
GOTO srli_normalize_shamt

srli_goto_advance_pc:
GOTO shift_advance_pc

srli_normalize_shamt:
# Normalize raw shamt8 to shamt5 by repeated subtraction of 32.
srli_norm_outer:
ADD x6, x4, x0
LI x7, 32
srli_norm_scan:
BEQ x7, x0, srli_norm_sub32
BEQ x6, x0, srli_norm_done
ADDI x6, x6, -1
ADDI x7, x7, -1
GOTO srli_norm_scan

srli_norm_sub32:
ADDI x4, x4, -32
GOTO srli_norm_outer

srli_norm_done:
# Read guest rs1 into x5 as a 32-bit host word.
BEQ x3, x0, srli_rs1_zero
ADDI x3, x3, -1
ADD x3, x3, x3
ADD x3, x3, x3
ADD x3, x3, x1
ADDI x3, x3, 8
LB x5, 0(x3)
LB x6, 1(x3)
SLLI x6, x6, 8
ADD x5, x5, x6
LB x6, 2(x3)
SLLI x6, x6, 16
ADD x5, x5, x6
LB x6, 3(x3)
SLLI x6, x6, 24
ADD x5, x5, x6
GOTO srli_source_ready

srli_rs1_zero:
ADD x5, x0, x0

srli_source_ready:
LI x7, 1            # mode 1 = SRLI
GOTO shift_apply_loop

handle_srai:
# Decode SRAI fields: [SRAI, rd, rs1, shamt8]. x5 still points at the guest
# instruction in encoded guest RAM.
LB x2, 1(x5)        # rd
LB x3, 2(x5)        # rs1
LB x4, 3(x5)        # raw shift payload byte

# Validate rd < 8. Invalid register wins before any architectural update.
ADD x6, x2, x0
LI x7, 8
srai_rd_check_loop:
BEQ x7, x0, srai_invalid_register_rd
BEQ x6, x0, srai_rd_valid
ADDI x6, x6, -1
ADDI x7, x7, -1
GOTO srai_rd_check_loop

srai_invalid_register_rd:
LI x4, 17           # stuck(.invalidRegister)
SB x4, 0(x1)
HALT

srai_rd_valid:
# Validate rs1 < 8. The shift payload byte is raw and is never invalid.
ADD x6, x3, x0
LI x7, 8
srai_rs1_check_loop:
BEQ x7, x0, srai_invalid_register_rs1
BEQ x6, x0, srai_rs1_valid
ADDI x6, x6, -1
ADDI x7, x7, -1
GOTO srai_rs1_check_loop

srai_invalid_register_rs1:
LI x4, 17           # stuck(.invalidRegister)
SB x4, 0(x1)
HALT

srai_rs1_valid:
# Writes to x0 are discarded after all register fields have been validated.
BEQ x2, x0, srai_goto_advance_pc
GOTO srai_normalize_shamt

srai_goto_advance_pc:
GOTO shift_advance_pc

srai_normalize_shamt:
# Normalize raw shamt8 to shamt5 by repeated subtraction of 32.
srai_norm_outer:
ADD x6, x4, x0
LI x7, 32
srai_norm_scan:
BEQ x7, x0, srai_norm_sub32
BEQ x6, x0, srai_norm_done
ADDI x6, x6, -1
ADDI x7, x7, -1
GOTO srai_norm_scan

srai_norm_sub32:
ADDI x4, x4, -32
GOTO srai_norm_outer

srai_norm_done:
# Read guest rs1 into x5 as a 32-bit host word.
BEQ x3, x0, srai_rs1_zero
ADDI x3, x3, -1
ADD x3, x3, x3
ADD x3, x3, x3
ADD x3, x3, x1
ADDI x3, x3, 8
LB x5, 0(x3)
LB x6, 1(x3)
SLLI x6, x6, 8
ADD x5, x5, x6
LB x6, 2(x3)
SLLI x6, x6, 16
ADD x5, x5, x6
LB x6, 3(x3)
SLLI x6, x6, 24
ADD x5, x5, x6
GOTO srai_source_ready

srai_rs1_zero:
ADD x5, x0, x0

srai_source_ready:
LI x7, 2            # mode 2 = SRAI
GOTO shift_apply_loop

shift_apply_loop:
BEQ x4, x0, shift_goto_write_result
LI x6, 1
BEQ x7, x6, shift_apply_srli
LI x6, 2
BEQ x7, x6, shift_apply_srai

shift_apply_slli:
SLLI x5, x5, 1
ADDI x4, x4, -1
GOTO shift_apply_loop

shift_apply_srli:
SRLI x5, x5, 1
ADDI x4, x4, -1
GOTO shift_apply_loop

shift_apply_srai:
SRAI x5, x5, 1
ADDI x4, x4, -1
GOTO shift_apply_loop

shift_goto_write_result:
GOTO shift_write_result

shift_write_result:
# Write the little-endian 32-bit result to rd. rd is known nonzero here.
ADD x6, x2, x0
ADDI x6, x6, -1
ADD x6, x6, x6
ADD x6, x6, x6
ADD x6, x6, x1
ADDI x6, x6, 8
SB x5, 0(x6)
SRLI x7, x5, 8
SB x7, 1(x6)
SRLI x7, x5, 16
SB x7, 2(x6)
SRLI x7, x5, 24
SB x7, 3(x6)

shift_advance_pc:
# Fallthrough pc := pc + 4. The pre-dispatch fetch-domain check ensures pc is
# aligned and <= 1020, so only byte0 carry into byte1 is possible.
LB x2, 4(x1)
LI x3, 64
ADD x3, x3, x3      # 128
ADD x3, x3, x3      # 256
ADDI x3, x3, -4     # 252
BEQ x2, x3, shift_pc_low_carry
ADDI x2, x2, 4
SB x2, 4(x1)
HALT

shift_pc_low_carry:
SB x0, 4(x1)
LB x2, 5(x1)
ADDI x2, x2, 1
SB x2, 5(x1)
HALT


handle_mul:
# Decode MUL fields: [MUL, rd, rs1, rs2]. x5 still points at the guest
# instruction in encoded guest RAM.
LB x2, 1(x5)        # rd
LB x3, 2(x5)        # rs1
LB x4, 3(x5)        # rs2

# Validate rd < 8. Invalid register wins before any architectural update.
ADD x6, x2, x0
LI x7, 8
mul_rd_check_loop:
BEQ x7, x0, mul_goto_invalid_register_rd
BEQ x6, x0, mul_rd_valid
ADDI x6, x6, -1
ADDI x7, x7, -1
GOTO mul_rd_check_loop

mul_goto_invalid_register_rd:
GOTO mul_invalid_register

mul_rd_valid:
# Validate rs1 < 8.
ADD x6, x3, x0
LI x7, 8
mul_rs1_check_loop:
BEQ x7, x0, mul_goto_invalid_register_rs1
BEQ x6, x0, mul_rs1_valid
ADDI x6, x6, -1
ADDI x7, x7, -1
GOTO mul_rs1_check_loop

mul_goto_invalid_register_rs1:
GOTO mul_invalid_register

mul_rs1_valid:
# Validate rs2 < 8.
ADD x6, x4, x0
LI x7, 8
mul_rs2_check_loop:
BEQ x7, x0, mul_goto_invalid_register_rs2
BEQ x6, x0, mul_rs2_valid
ADDI x6, x6, -1
ADDI x7, x7, -1
GOTO mul_rs2_check_loop

mul_goto_invalid_register_rs2:
GOTO mul_invalid_register

mul_rs2_valid:
# Writes to x0 are discarded after all register fields have been validated.
BEQ x2, x0, mul_goto_advance_pc
GOTO mul_prepare_rs1

mul_invalid_register:
LI x4, 17           # stuck(.invalidRegister)
SB x4, 0(x1)
HALT

mul_goto_advance_pc:
GOTO shift_advance_pc

mul_prepare_rs1:
# Read guest rs1 into x5 as a 32-bit host word. x0 is implicit zero.
BEQ x3, x0, mul_rs1_zero
ADDI x3, x3, -1
ADD x3, x3, x3
ADD x3, x3, x3
ADD x3, x3, x1
ADDI x3, x3, 8
LB x5, 0(x3)
LB x6, 1(x3)
SLLI x6, x6, 8
ADD x5, x5, x6
LB x6, 2(x3)
SLLI x6, x6, 16
ADD x5, x5, x6
LB x6, 3(x3)
SLLI x6, x6, 24
ADD x5, x5, x6
GOTO mul_prepare_rs2

mul_rs1_zero:
ADD x5, x0, x0

mul_prepare_rs2:
# Read guest rs2 into x6 as a 32-bit host word. x0 is implicit zero.
BEQ x4, x0, mul_rs2_zero
ADDI x4, x4, -1
ADD x4, x4, x4
ADD x4, x4, x4
ADD x4, x4, x1
ADDI x4, x4, 8
LB x6, 0(x4)
LB x7, 1(x4)
SLLI x7, x7, 8
ADD x6, x6, x7
LB x7, 2(x4)
SLLI x7, x7, 16
ADD x6, x6, x7
LB x7, 3(x4)
SLLI x7, x7, 24
ADD x6, x6, x7
GOTO mul_sources_ready

mul_rs2_zero:
ADD x6, x0, x0

mul_sources_ready:
# Host MUL implements guest MUL exactly for the same 32-bit ISA.
MUL x5, x5, x6

# Write the little-endian 32-bit result to rd. rd is known nonzero here.
ADDI x2, x2, -1
ADD x2, x2, x2
ADD x2, x2, x2
ADD x2, x2, x1
ADDI x2, x2, 8
SB x5, 0(x2)
SRLI x6, x5, 8
SB x6, 1(x2)
SRLI x6, x5, 16
SB x6, 2(x2)
SRLI x6, x5, 24
SB x6, 3(x2)
GOTO shift_advance_pc

handle_sb:
# Decode SB fields: [SB, rs2, rs1, off8]. x5 still points at the guest
# instruction in encoded guest RAM.
LB x2, 1(x5)        # rs2
LB x3, 2(x5)        # rs1
LB x4, 3(x5)        # signed offset byte

# Validate rs2 < 8. Invalid register wins before data-domain checks.
ADD x6, x2, x0
LI x7, 8
sb_rs2_check_loop:
BEQ x7, x0, sb_invalid_register_rs2
BEQ x6, x0, sb_rs2_valid
ADDI x6, x6, -1
ADDI x7, x7, -1
JMP sb_rs2_check_loop

sb_invalid_register_rs2:
LI x4, 17           # stuck(.invalidRegister)
SB x4, 0(x1)
HALT

sb_rs2_valid:
# Validate rs1 < 8.
ADD x6, x3, x0
LI x7, 8
sb_rs1_check_loop:
BEQ x7, x0, sb_invalid_register_rs1
BEQ x6, x0, sb_rs1_valid
ADDI x6, x6, -1
ADDI x7, x7, -1
JMP sb_rs1_check_loop

sb_invalid_register_rs1:
LI x4, 17           # stuck(.invalidRegister)
SB x4, 0(x1)
HALT

sb_rs1_valid:
# Read the low byte of guest rs2 into x2. x0 stores as byte zero.
BEQ x2, x0, sb_rs2_zero
ADD x6, x2, x0
ADDI x6, x6, -1
ADD x6, x6, x6
ADD x6, x6, x6
ADD x6, x6, x1
ADDI x6, x6, 8
LB x2, 0(x6)
JMP sb_rs2_value_ready

sb_rs2_zero:
ADD x2, x0, x0

sb_rs2_value_ready:
# Read guest rs1 into x5 as a 32-bit host word. x0 is implicit zero; x1..x7
# are encoded as little-endian slots at stateBase+8+(idx-1)*4.
BEQ x3, x0, sb_rs1_zero
ADD x6, x3, x0
ADDI x6, x6, -1
ADD x6, x6, x6
ADD x6, x6, x6
ADD x6, x6, x1
ADDI x6, x6, 8
LB x5, 0(x6)
LB x7, 1(x6)
LI x3, 8
sb_shift_b1_loop:
BEQ x3, x0, sb_shift_b1_done
ADD x7, x7, x7
ADDI x3, x3, -1
JMP sb_shift_b1_loop
sb_shift_b1_done:
ADD x5, x5, x7
LB x7, 2(x6)
LI x3, 16
sb_shift_b2_loop:
BEQ x3, x0, sb_shift_b2_done
ADD x7, x7, x7
ADDI x3, x3, -1
JMP sb_shift_b2_loop
sb_shift_b2_done:
ADD x5, x5, x7
LB x7, 3(x6)
LI x3, 24
sb_shift_b3_loop:
BEQ x3, x0, sb_shift_b3_done
ADD x7, x7, x7
ADDI x3, x3, -1
JMP sb_shift_b3_loop
sb_shift_b3_done:
ADD x5, x5, x7
JMP sb_apply_offset

sb_rs1_zero:
ADD x5, x0, x0

sb_apply_offset:
# Sign-extend dynamic off8 and add it to the 32-bit rs1 value in x5.
ADD x6, x4, x0
LI x7, 64
ADD x7, x7, x7      # 128
sb_off_sign_loop:
BEQ x7, x0, sb_off_negative
BEQ x6, x0, sb_off_positive
ADDI x6, x6, -1
ADDI x7, x7, -1
JMP sb_off_sign_loop

sb_off_positive:
ADD x5, x5, x4
JMP sb_data_addr_ready

sb_off_negative:
ADDI x7, x0, -1     # 0xffffffff
ADD x7, x7, x7      # -2
ADD x7, x7, x7      # -4
ADD x7, x7, x7      # -8
ADD x7, x7, x7      # -16
ADD x7, x7, x7      # -32
ADD x7, x7, x7      # -64
ADD x7, x7, x7      # -128
ADD x7, x7, x7      # -256
ADD x4, x4, x7
ADD x5, x5, x4

sb_data_addr_ready:
# Check data address x5 is in guest RAM domain 0..1023. The explicit 1024
# boundary check keeps the canonical OOB case fast; the scan handles the rest.
LI x6, 64
ADD x6, x6, x6      # 128
ADD x6, x6, x6      # 256
ADD x6, x6, x6      # 512
ADD x6, x6, x6      # 1024
BEQ x5, x6, sb_data_oob
ADD x6, x0, x0      # candidate address
LI x7, 64
ADD x7, x7, x7      # 128
ADD x7, x7, x7      # 256
ADD x7, x7, x7      # 512
ADD x7, x7, x7      # 1024 remaining candidates
sb_domain_loop:
BEQ x7, x0, sb_data_oob
BEQ x5, x6, sb_data_in_domain
ADDI x6, x6, 1
ADDI x7, x7, -1
JMP sb_domain_loop

sb_data_oob:
LI x4, 20           # stuck(.outOfBounds)
SB x4, 0(x1)
HALT

sb_data_in_domain:
# Store guest rs2's low byte x2 at data address x5 in encoded guest RAM.
LI x6, 64
SLLI x6, x6, 9      # 32768
ADD x6, x6, x5
SB x2, 0(x6)

# Fallthrough pc := pc + 4. The pre-dispatch fetch-domain check ensures pc is
# aligned and <= 1020, so only byte0 carry into byte1 is possible.
LB x2, 4(x1)
LI x3, 64
ADD x3, x3, x3      # 128
ADD x3, x3, x3      # 256
ADDI x3, x3, -4     # 252
BEQ x2, x3, sb_pc_low_carry
ADDI x2, x2, 4
SB x2, 4(x1)
HALT

sb_pc_low_carry:
SB x0, 4(x1)
LB x2, 5(x1)
ADDI x2, x2, 1
SB x2, 5(x1)
HALT

handle_lb:
# Decode LB fields: [LB, rd, rs1, off8]. x5 still points at the guest
# instruction in encoded guest RAM.
LB x2, 1(x5)        # rd
LB x3, 2(x5)        # rs1
LB x4, 3(x5)        # signed offset byte

# Validate rd < 8. Invalid register wins before data-domain checks.
ADD x6, x2, x0
LI x7, 8
lb_rd_check_loop:
BEQ x7, x0, lb_invalid_register_rd
BEQ x6, x0, lb_rd_valid
ADDI x6, x6, -1
ADDI x7, x7, -1
JMP lb_rd_check_loop

lb_invalid_register_rd:
LI x4, 17           # stuck(.invalidRegister)
SB x4, 0(x1)
HALT

lb_rd_valid:
# Validate rs1 < 8.
ADD x6, x3, x0
LI x7, 8
lb_rs1_check_loop:
BEQ x7, x0, lb_invalid_register_rs1
BEQ x6, x0, lb_rs1_valid
ADDI x6, x6, -1
ADDI x7, x7, -1
JMP lb_rs1_check_loop

lb_invalid_register_rs1:
LI x4, 17           # stuck(.invalidRegister)
SB x4, 0(x1)
HALT

lb_rs1_valid:
# Read guest rs1 into x5 as a 32-bit host word. x0 is implicit zero; x1..x7
# are encoded as little-endian slots at stateBase+8+(idx-1)*4.
BEQ x3, x0, lb_rs1_zero
ADD x6, x3, x0
ADDI x6, x6, -1
ADD x6, x6, x6
ADD x6, x6, x6
ADD x6, x6, x1
ADDI x6, x6, 8
LB x5, 0(x6)
LB x7, 1(x6)
LI x3, 8
lb_shift_b1_loop:
BEQ x3, x0, lb_shift_b1_done
ADD x7, x7, x7
ADDI x3, x3, -1
JMP lb_shift_b1_loop
lb_shift_b1_done:
ADD x5, x5, x7
LB x7, 2(x6)
LI x3, 16
lb_shift_b2_loop:
BEQ x3, x0, lb_shift_b2_done
ADD x7, x7, x7
ADDI x3, x3, -1
JMP lb_shift_b2_loop
lb_shift_b2_done:
ADD x5, x5, x7
LB x7, 3(x6)
LI x3, 24
lb_shift_b3_loop:
BEQ x3, x0, lb_shift_b3_done
ADD x7, x7, x7
ADDI x3, x3, -1
JMP lb_shift_b3_loop
lb_shift_b3_done:
ADD x5, x5, x7
JMP lb_apply_offset

lb_rs1_zero:
ADD x5, x0, x0

lb_apply_offset:
# Sign-extend dynamic off8 and add it to the 32-bit rs1 value in x5.
ADD x6, x4, x0
LI x7, 64
ADD x7, x7, x7      # 128
lb_off_sign_loop:
BEQ x7, x0, lb_off_negative
BEQ x6, x0, lb_off_positive
ADDI x6, x6, -1
ADDI x7, x7, -1
JMP lb_off_sign_loop

lb_off_positive:
ADD x5, x5, x4
JMP lb_data_addr_ready

lb_off_negative:
ADDI x7, x0, -1     # 0xffffffff
ADD x7, x7, x7      # -2
ADD x7, x7, x7      # -4
ADD x7, x7, x7      # -8
ADD x7, x7, x7      # -16
ADD x7, x7, x7      # -32
ADD x7, x7, x7      # -64
ADD x7, x7, x7      # -128
ADD x7, x7, x7      # -256
ADD x4, x4, x7
ADD x5, x5, x4

lb_data_addr_ready:
# Check data address x5 is in guest RAM domain 0..1023. The explicit 1024
# boundary check keeps the canonical OOB case fast; the scan handles the rest.
LI x6, 64
ADD x6, x6, x6      # 128
ADD x6, x6, x6      # 256
ADD x6, x6, x6      # 512
ADD x6, x6, x6      # 1024
BEQ x5, x6, lb_data_oob
ADD x6, x0, x0      # candidate address
LI x7, 64
ADD x7, x7, x7      # 128
ADD x7, x7, x7      # 256
ADD x7, x7, x7      # 512
ADD x7, x7, x7      # 1024 remaining candidates
lb_domain_loop:
BEQ x7, x0, lb_data_oob
BEQ x5, x6, lb_data_in_domain
ADDI x6, x6, 1
ADDI x7, x7, -1
JMP lb_domain_loop

lb_data_oob:
LI x4, 20           # stuck(.outOfBounds)
SB x4, 0(x1)
HALT

lb_data_in_domain:
# Load guest RAM byte at data address x5 into x6.
LI x6, 64
SLLI x6, x6, 9      # 32768
ADD x6, x6, x5
LB x6, 0(x6)        # zero-extended loaded byte

# Write loaded byte to rd unless rd is x0.
BEQ x2, x0, lb_skip_write
ADD x7, x2, x0
ADDI x7, x7, -1
ADD x7, x7, x7
ADD x7, x7, x7
ADD x7, x7, x1
ADDI x7, x7, 8
SB x6, 0(x7)
SB x0, 1(x7)
SB x0, 2(x7)
SB x0, 3(x7)

lb_skip_write:
# Fallthrough pc := pc + 4. The pre-dispatch fetch-domain check ensures pc is
# aligned and <= 1020, so only byte0 carry into byte1 is possible.
LB x2, 4(x1)
LI x3, 64
ADD x3, x3, x3      # 128
ADD x3, x3, x3      # 256
ADDI x3, x3, -4     # 252
BEQ x2, x3, lb_pc_low_carry
ADDI x2, x2, 4
SB x2, 4(x1)
HALT

lb_pc_low_carry:
SB x0, 4(x1)
LB x2, 5(x1)
ADDI x2, x2, 1
SB x2, 5(x1)
HALT
