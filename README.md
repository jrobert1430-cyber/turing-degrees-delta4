# `turing-degrees-delta4`: Rigidity-Free Uniform $\Delta_4$-Definability of the Turing Jump ($w = x'$), Iterated Jumps ($w = x^{(k)}$), and $\mathbf{0}^{(k)}$ in $(\mathcal{D}, \le_T)$

**Author:** Josh Roberts  
**Toolchain:** Zero-dependency Lean `4.36.0` (`12/12` build jobs, `42/42` audited theorems strictly `[propext, Classical.choice, Quot.sound]`, `0` errors, `0` warnings, `0` `sorry`, `0` custom axioms)  
**License:** MIT

## Headline Result

In the pure partial-order language $\mathcal{L} = \{\le\}$ of the Turing degrees $(\mathcal{D}, \le_T)$, we construct concrete, parameter-free **$\Delta_4$ ($\Sigma_4 \cap \Pi_4$)** first-order formulas—with **zero reliance on global rigidity of $(\mathcal{D}, \le_T)$**—defining:

1. **The binary Turing jump relation** $w = x'$ (`JumpSigma4`, `JumpPi4`, free variables $\{0, 1\}$);
2. **Every $k$-th iterated Turing jump relation** $w = x^{(k)}$ (`IterJumpSigma4 k`, `IterJumpPi4 k`, uniform 4 quantifier blocks independent of $k$);
3. **Every finite Turing jump singleton** $\mathbf{0}^{(k)}$ (`ZeroJumpSigma4 k`, `ZeroJumpPi4 k`, free variable $\{0\}$).

### Why This Matters & Comparison to Prior Work

| Result | Target | Quantifier Complexity | Global Rigidity of $\mathcal{D}$ Needed? | Lean 4 Mechanization |
|---|---|---:|---|---|
| Shore (2007, *JML*) | $w = x'$ / $\mathbf{0}'$ | $\Pi_9$ | No | None |
| Shore (2007, *JML*) | $w = x''$ | $\Sigma_7 \land \Pi_7$ | No | None |
| `turing-degrees-delta6` (Roberts, Dec 2026) | $w = x'$, $w = x^{(k)}$, arith. singletons | $\Delta_6$ | No | Lean 4.36 (`13,486` LOC, `80/80`) |
| `Mira-Cult/math@67e4d74` (Dec 7, 2026, unrefereed) | Arithmetic singletons $x = a$ only (not $w = x'$) | $\Delta_4$ | **Yes** (unrefereed Sept 2026 preprint) | None (`0` LOC) |
| **This Work (`turing-degrees-delta4`)** | **$w = x'$, $w = x^{(k)}$, and $\mathbf{0}^{(k)}$** | **$\Delta_4$ ($\Sigma_4 \cap \Pi_4$)** | **No** (Shore–Slaman 1999 only!) | **Lean 4.36 (`4` modules, `42/42` audited)** |

**Key Mathematical Insight:** To define the binary jump relation $w = x'$ via three nested charts ($I_0 \subseteq I_1 \subseteq I_2$) and a $\Sigma_2$ XOR-meet degree-output decoder, an accepted trial chart does **not** need $f_0(x) = x$ (and therefore never needs $\operatorname{Aut}(\mathcal{D}) = \{\mathrm{id}\}$). It only needs $f_0 : I_0 \xrightarrow{\sim} I_0$ to **preserve the Turing jump** on $I_0$:
$$F_0(i_0, x) \land F_0(i_1, w) \land X_{i_1}^{(0)} = (X_{i_0}^{(0)})' \;\implies\; w = f_0(d_0') = (f_0(d_0))' = x'.$$
Killing all countably many non-jump-preserving automorphisms of $I_0$ arithmetical in a presentation $P$ requires **only Shore–Slaman (1999)** (published, refereed: every global automorphism of $\mathcal{D}$ preserves the Turing jump) together with **Slaman–Woodin** Theorems 4.1.4, 4.1.7, and 4.4.3—eliminating all dependence on the unrefereed Sept 2026 global-rigidity preprint.

## Reproducible Verification

```bash
lake build
lake env lean scripts/audit_axioms.lean
```

See [`docs/VERIFICATION_BOUNDARY.md`](docs/VERIFICATION_BOUNDARY.md) for the exact separation between kernel-checked theorems, classical 1954–2011 computability interfaces (`ClassicalThreeChartAxioms`), and the paper-level chart-decoding boundary (`ChartFormulaBridge`).

## AI-Assistance Disclosure

In preparing this formalization, documentation, and accompanying manuscript, the author used custom locally trained reasoning models and an automated verification harness developed by the author, alongside general-purpose large language model assistants (Gemini and Claude), to assist with proof search, prenex verification, literature cross-checking, and manuscript drafting. Every formal theorem claimed in this repository is kernel-checked by Lean 4.36.0 (`lake build` and `scripts/audit_axioms.lean`) with zero `sorry` and zero custom axioms; no LLM is required to verify any formal result.
