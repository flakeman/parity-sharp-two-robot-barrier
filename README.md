# An Exact Parity-Aware Separation Barrier for Two Quantized Robots

Formalized in Lean 4 (`leanprover/lean4:v4.36.0`) by **Vladimir Kulanov**.

## Statement
\text{For integers }\ell_x,u_x,\ell_y,u_y,c,d,p,\text{ let }F=\{(x,y)\in\mathbb Z^2:\ell_x\le x\le u_x,\;\ell_y\le y\le u_y,\;c\le y-x\le d,\;y-x\equiv p\pmod 2\}.\quad L=\max(c,\ell_y-u_x),\qquad M=p+2\left\lfloor\frac{L-p+1}{2}\right\rfloor.\qquad F\ne\varnothing\;\Longrightarrow\;\min_{(x,y)\in F}(y-x)=M.\qquad\text{In particular, if }F\ne\varnothing,\quad\forall t\in\mathbb Z,\quad\bigl[\forall(x,y)\in F,\;y-x-t\ge0\bigr]\iff t\le M.

## Verify
```bash
lake build
```
