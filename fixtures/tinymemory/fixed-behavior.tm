LB   x2, 0(x1)
BEQ  x2, x0, halt
ADDI x2, x2, 1
SB   x2, 0(x1)
halt:
HALT
