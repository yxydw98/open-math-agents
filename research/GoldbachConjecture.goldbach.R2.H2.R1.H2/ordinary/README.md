# The ordinary Goldbach progression error

For even $n$, put $D=\lfloor\sqrt{\lfloor n/\lfloor n^{1/4}\rfloor\rfloor}\rfloor$. This note concerns the sum

$$
E(n)=\sum_{\substack{1\le d\le D\\(d,n)=1}}
 |\mu(d)|\log d\,
 \left|\theta(n;d,n)-\frac{n}{\varphi(d)}\right|.
$$

Here $\theta(n;d,n)$ sums $\log p$ over **all** primes $p\le n$ congruent to $n$ modulo $d$. The target is $E(n)\le319n/1600$ for every even $n\ge10^8$. The previous Lean comparison transfers this bound to the catalogue's filtered Goldbach step. [Exact definitions and comparison](../extension/TailComparison.lean)

| Even inputs | Result | Evidence |
| --- | --- | --- |
| $10^8\le n\le10^9$ | $E(n)<0.119n$ | Two independent integer programs agree on all 923 window scores, using 50,847,534 primes. [Scores](windows.csv) · [Verifier result](result.json) |
| $10^8\le n\le10^{11}$ | $E(n)<0.178n$ | 695 windows using the published modulus-specific square-root bounds of Bennett, Martin, O'Bryant and Rechnitzer (BMOR). [Table calculation](check_tables.py) |
| $10^{11}\le n\le102{,}000{,}000{,}000$ | $E(n)<0.189n$ | 20 more windows use the same table at $10^{11}$ and an elementary upper bound for the primes added to each progression. [Exact verdict](table-verdict.json) |
| $\log n\ge15000$ | $E(n)\le37n/250=0.148n$ | The derivation below uses published character estimates and the real-zero bound stated in Banks's 2026 preprint. Lean checks the implication from the three explicit character inequalities. [Lean theorem](LiteratureBridge.lean) · [Kernel verdict](lean-verdict.json) |

The interval $102{,}000{,}000{,}000<n<e^{15000}$ remains open in this argument.

## The finite range

BMOR give $|\theta(x;d,a)-x/\varphi(d)|\le b_\theta(d)\sqrt{x}$ for every reduced $a$ and $1\le x\le x_2(d)$. For the odd moduli used here, $x_2(d)\ge10^{11}$ up to $d=10^5$, and $x_2(d)\ge10^{12}$ up to $d=10^4$. We use the ordinary $\theta$ column of their table. [Theorem 1.9 and Appendix A.3](https://arxiv.org/pdf/1802.00085) · [Authors’ data](https://nt.math.ubc.ca/BeMaObRe/b-psi-theta-pi/b-all-overall.txt)

On a closed window $[l,h]$, the integer $K=\lfloor\sqrt{\lfloor h/\lfloor l^{1/4}\rfloor\rfloor}\rfloor$ majorizes every $D(n)$. We include every odd squarefree $3\le d\le K$, which majorizes the sum for any even $n$ in that window. Through $10^{11}$ the required upper ratio is at most $\sum_{d} b_\theta(d)\log d/\sqrt l$. The checker rounds each tabulated $b_\theta(d)$ upward and adds $10^{-6}$. It bounds $\log d$ above by $6932\,\mathrm{bitlength}(d^{16})/160000$ and $\sqrt l$ below by its integer floor. This uses $\log 2<0.6932$, also verified by the independent prime checker. The largest of these 695 rational bounds is $71769463935839/404000000000000$.

For the last 20 windows let $A=10^{11}$. For $d\le10^4$ the table still applies directly at $n$. For $d>10^4$, fix the reduced residue $a=n\bmod d$ and apply the table **at $A$ in that same residue**. In $(A,h]$ there are at most $k=\lceil(h-A)/d\rceil$ consecutive progression indices. Choose successive primes up to 43 which do not divide $d$, and let $M$ be their product. The allowable indices form a translate of the reduced residues modulo $M$. If $s$ primes were chosen, two upper bounds for their count are

$$
\left\lceil \frac{k}{M}\right\rceil\varphi(M),\qquad
\left\lceil \frac{k\varphi(M)}{M}\right\rceil+2^s .
$$

The first covers the indices by complete periods. For the second, inclusion–exclusion has $2^s$ terms, and each count in a residue class differs from its length divided by the modulus by at most one. All primes in $(A,h]$ survive these exclusions. Let $C$ be the smallest of the resulting upper bounds and $k$. The additional absolute error is at most

$$
\max\left\{\frac{h-A}{\varphi(d)},\ C\log h-\frac{l-A}{\varphi(d)}\right\}.
$$

Adding $b_\theta(d)\sqrt A$ and summing gives a largest ratio of $123244028516250022987/652160000000000000000$ on $[101{,}900{,}000{,}000,102{,}000{,}000{,}000]$. Every comparison in the checker uses integers or exact fractions.

The separate sieve through $10^9$ encloses the actual prime sums at both ends of each window. Ordinary mode includes primes through the endpoint. Its deficit bound uses monotonicity of $\theta$ in the fixed residue without a correction for primes dividing $n$. The independent Python implementation reproduces the certificate using a different sieve and exact histograms. [C++ verifier](../extension/verify.cpp) · [Independent verifier](../extension/crosscheck.py)

## An explicit infinite tail

Write $L=\log n$, $R=\lceil L^8\rceil$, and assume $L\ge15000$. For a primitive conductor $r$ define

$$
W_r=\sum_{\substack{d\le D,\ (d,n)=1\\r\mid d}}\frac{|\mu(d)|\log d}{\varphi(d)},\qquad
P_r=\sum_{\chi\bmod r}^{*}|\psi(n,\chi)-n\mathbf1_{\chi=\chi_0}|.
$$

The asterisk selects primitive characters. The existing finite Fourier decomposition gives $2rW_r\le L^2$ and bounds $E(n)$ by $\sum W_rP_r$, an imprimitive-character cost at most $n/250$, and a prime-power cost. For the latter, $D^5\le n^2$ and $\psi(n)-\theta(n)\le2\sqrt n L$ bound the cost by $2n^{9/10}L^2\le n/1000$. [Earlier conductor decomposition](https://github.com/turtleizzy/open-math-agents/tree/ee4cf3adcadc1d415e448a5db9cf5f3b0188cd9c/research/GoldbachConjecture.goldbach.R2.H2.R1.H2) · [Ordinary error and both costs](EffectiveOrdinary.lean)

**Large conductors.** Akbary and Hambrook's Theorem 1.2 bounds the $r/\varphi(r)$-weighted sum of the maximum of the uncentered primitive $|\psi(y,\chi)|$ over $y\le n$. Taking $y=n$, raising $48.83236\ldots$ to 49 and $L^{7/2}$ to $L^4$ gives exactly the upper envelope used by the Lean proof. Partial summation yields $\sum_{R<r\le D}W_rP_r\le n/500$. In the earlier proof the threshold was $L\ge10^6$. The degree-24 term of $e^{L/10}$ already proves $10^6 L^8\le e^{L/10}$ for $L\ge15000$. [Akbary–Hambrook, Theorem 1.2](https://arxiv.org/pdf/1309.2730) · [Sharper threshold](SharperVaughan.lean)

**Small conductors.** In Bordignon's published Theorem 1.2 use Table 6 with $(Y_0,\alpha_1,\alpha_2)=(8.8,9,4)$ and $C=0.0073$. We have $\log L>8.8$ and $R\le2L^8\le L^9$. For each $3\le r\le R$, equation (3) bounds the uncentered sum of all $|\psi(n,\chi)|$ by $n+Cn/L^4$ plus at most one term $n^\beta/\beta$. Theorem 1.1 supplies the local zero region and the Landau–Page uniqueness bound with $R_1=2.0452$. An imprimitive character has the same zeros in $0<\Re s<1$ as its inducing primitive character because its extra Euler factors have zeros only on $\Re s=0$. [Bordignon, Theorems 1.1–1.2 and Table 6](https://nyjm.albany.edu/j/2021/27-54v.pdf)

Any local exceptional zero has $\beta>1/2$. If $1-\beta\ge1/(2R_1\log R)$, then $(1-\beta)37\log L\ge1$. The same inequality holds for any such zero of primitive conductor $f\le10^{10}$ by the Lu–Zaman–Zhao bound $1-\beta\ge1/(5\log f)$ and $\log(10^{10})<24$. In both cases $n^{\beta-1}/\beta\le L^{-4}$. Lean checks this using $155(\log L)^2\le L$ for $L\ge15000$. [Lu–Zaman–Zhao](https://doi.org/10.1090/mcom/4268) · [Real-variable estimates](LiteratureBridge.lean)

There is at most one primitive character responsible for any remaining term. Its conductor $f$ is at least $10^{10}$, and it can appear only for $f\mid r$. Banks's Theorem 1.1 gives $(1-\beta)\log f\ge3/1000$. The local zero region gives $\beta\ge9/10$ for those moduli. Thus the residual term is bounded by

$$
B(r)=\mathbf1_{f\mid r}\frac{10n}{9}\exp\!\left(-\frac{3L}{1000\log f}\right).
$$

If there is no such character, take any $f>R$ with $f\ge10^{10}$. This use of Banks's 2026 preprint is an external input to the infinite-tail argument. [Banks, Theorem 1.1](https://arxiv.org/abs/2610.15483)

**Centering the principal character.** At modulus 3, sum Bordignon's equation (2) over the two reduced classes. The missing powers of 3 contribute at most $L$. Hence $|\psi(n)-n|\le(1+C)n/L^4+L\le2n/L^4$. Replacing $\psi(n)$ by the principal-character sum at $r$ omits at most $rL$, since each prime dividing $r$ contributes at most $L$ from all its powers. The inequalities $rL\le L^{10}$ and $2L^{14}\le e^L=n$ give principal error at most $4n/L^4$. At $r=1,2$ the only character is principal, so the uncentered sum also satisfies the needed bound. At every $r\le R$, changing the uncentered sum to the centered sum costs at most twice the principal error after subtracting $n$. Restricting to primitive characters gives $P_r\le10n/L^4+B(r)$. [Centering lemma and polynomial bound](LiteratureBridge.lean)

**Summing the exceptional term.** The regular small-conductor part costs at most $(10n/L^4)(L^2/2)(1+L)\le n/1000$. For $f\le R$, summing only over multiples of $f$ gives

$$
\frac1n\sum_{r\le\min(R,D)}W_r B(r)
\le \frac{L^2}{2f}\bigl(1+\log(R/f)\bigr)\frac{10}{9}e^{-t},
\qquad u=\log f,\quad t=\frac{3L}{1000u}.
$$

For $f>R$ the sum is zero. Otherwise $u\ge23$ and $u^2/f\le576/10^{10}$ by monotonicity of $\log f/\sqrt f$. From $\log(23000/3)<9$ and $\log y\le y-1$ applied to $u/23$ and $t$, one gets $1+\log(R/f)\le43+8t$. Finally $t^2e^{-t}\le3/5$ and $t^3e^{-t}\le3/2$. Substitution gives an upper ratio of $84/625<7/50$. This estimate covers all multiples of the exceptional conductor, including imprimitive occurrences in the small-modulus estimate. [Lean proof of the exceptional-family bound](ExceptionalFamily.lean)

Combining the regular, exceptional, large-conductor, prime-power and imprimitive costs gives

$$
E(n)\le n\left(\frac1{1000}+\frac7{50}+\frac1{500}+\frac1{1000}+\frac1{250}\right)
=\frac{37n}{250}<\frac{319n}{1600}.
$$

Lean checks the transfer with three explicit hypotheses for the uncentered character sum, the principal-character error and the primitive mean. The cited papers and the BMOR computations are external to the kernel. The axiom report and source pins are in the verdict. [Final theorem](LiteratureBridge.lean) · [Kernel verdict](lean-verdict.json)

## The remaining interval

Individual all-$x$ progression estimates from BMOR do not close the gap left by their square-root data. At $n=2\cdot10^{11}$ the cutoff is 17,303. There are 2,464 eligible $d>10^4$. For each one the tabulated $c_\theta(d)$ is at least $0.002$, and $x_\theta(d)\le708242$. Even these moduli alone contribute more than $2464\cdot0.002\cdot9/27>1.64$ to the upper ratio obtained from $c_\theta(d)n/\log n$. This diagnoses the loss in that way of adding the published estimates. It gives no lower bound on the actual $E(n)$. [BMOR coefficient table](https://nt.math.ubc.ca/BeMaObRe/c-psi-theta-pi/c_all_rounded.txt) · [Validity thresholds](https://nt.math.ubc.ca/BeMaObRe/x-psi-theta-pi/x0-all-xm-xe.txt)

## Reproduction

With this repository as the working directory, set the two directory variables below. The table checker uses the Python standard library and authenticates the data by SHA-256. The direct independent checker uses NumPy.

```sh
step=research/GoldbachConjecture.goldbach.R2.H2.R1.H2
scratch=.oma/goldbach-ordinary
mkdir -p "$scratch"
curl -fsSL https://nt.math.ubc.ca/BeMaObRe/b-psi-theta-pi/b-all-overall.txt -o "$scratch/bmor-b.txt"
python3 "$step/ordinary/check_tables.py" "$scratch/bmor-b.txt"
c++ -O3 -std=c++17 "$step/extension/verify.cpp" -o "$scratch/verify"
"$scratch/verify" 100000000 1000000000 400 "$scratch/windows.csv" --ordinary
cmp "$scratch/windows.csv" "$step/ordinary/windows.csv"
python3 "$step/extension/crosscheck.py" "$scratch/windows.csv" --lower 100000000 --upper 1000000000 --ordinary
```

The C++ build uses Boost.Multiprecision headers. For the Lean build, use the pinned checkouts and toolchain described in the earlier extension. Pass the paths to them in the following command. It stages the exact catalogue reductions, recompiles their dependencies and audits the axioms of the new theorems. [Checkout instructions](../extension/README.md)

```sh
python3 "$step/extension/lean_extension.py" --ordinary-only --repository . \
  --reference "$REFERENCE" --formal-conjectures "$FORMAL" --lean "$LEAN" \
  --build-dir "$scratch/replay" --jobs 3
```
