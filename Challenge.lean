module

public import Mathlib

/-!
# VacuumTransport: advertised statements

This file is the trusted statement surface of the `VacuumTransport` formalization of the
finite-dimensional algebra and the order of limits of *Vacuum transport without a prescribed
wavelength* (https://doi.org/10.5281/zenodo.25190471). It imports only Mathlib.

Everything is stated for the flat Minkowski metric `b = diag(-1, +1, …, +1)` on `ℝ^m`.
Covectors are functions `Fin m → ℝ` and covariant two-tensors are real `m × m` matrices.
All contractions use the inverse metric `b⁻¹ = diag η` (and `b = b⁻¹`, `j_b = 1`).

Every definition below is restated verbatim, in the same order, from the library module
`VacuumTransport.Defs`, so that `lake comparator` can check that it is the very definition used
by `Solution.lean`. The definitions in `VacuumTransport.Spec` are helpers that phrase the
covariance ideal and the flat-band hypotheses with Mathlib notions only (linear maps, `∧`, `∃`)
instead of the library's structures. Each advertised result is a theorem in
`VacuumTransport.Main`, proved here by `sorry`; `Solution.lean` proves the same statements from
the library.

The analytic content of the paper (harmonic analysis, Gérard's defect-measure theorem, the
passage from the cubic to the transport identity) is *not* formalized. The multiscale
statements at the end take the paper's analytic conclusions as explicit hypotheses and prove
only that the limits, taken in the paper's order, force the cubic to vanish.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace VacuumTransport

/-! ## Minkowski contractions and the Hessian symbol (library module `ActionHessian`) -/

section ActionHessian

open Finset

/-- Covectors on `ℝ^m`. -/
abbrev Cov (m : ℕ) := Fin m → ℝ
/-- Covariant two-tensors on `ℝ^m`, as real `m × m` matrices (not assumed symmetric). -/
abbrev Mat (m : ℕ) := Matrix (Fin m) (Fin m) ℝ

variable {m : ℕ} [NeZero m]

/-- Symmetry of a two-tensor: `U a c = U c a` for all indices. -/
def IsSymmM (U : Mat m) : Prop := ∀ a c, U a c = U c a

/-- Minkowski signature `(-+⋯+)`: `η 0 = -1` and `η i = 1` for `i ≠ 0`; `b = b⁻¹ = diag η`. -/
def η (i : Fin m) : ℝ := if i = 0 then -1 else 1

/-- The inverse-metric pairing `b⁻¹(x, y) = Σ_a η_a x_a y_a`. -/
def bdot (x y : Cov m) : ℝ := ∑ a, η a * x a * y a
/-- The quadratic form `q_b(ξ) = b⁻¹(ξ, ξ)`; `ξ` is null when `qb ξ = 0`. -/
def qb (x : Cov m) : ℝ := bdot x x
/-- The contraction `U_ξ = U(ξ♯, ·)`, i.e. `(U_ξ)_c = Σ_a η_a ξ_a U_ac`. -/
def contr (U : Mat m) (x : Cov m) : Cov m := fun c => ∑ a, η a * x a * U a c
/-- The metric trace `tr_b U = Σ_a η_a U_aa`. -/
def trb (U : Mat m) : ℝ := ∑ a, η a * U a a
/-- The metric inner product of two-tensors `⟨U, W⟩_b = Σ_{a,c} η_a η_c U_ac W_ac`. -/
def ipb (U W : Mat m) : ℝ := ∑ a, ∑ c, η a * η c * U a c * W a c
/-- The symmetrized product `x ⊙ y = x ⊗ y + y ⊗ x`; gauge tensors are `ξ ⊙ v`. -/
def sym (x y : Cov m) : Mat m := Matrix.of fun a c => x a * y c + y a * x c
/-- The Euclidean (Frobenius) pairing `Σ_{a,c} U_ac W_ac`. -/
def frob (U W : Mat m) : ℝ := ∑ a, ∑ c, U a c * W a c

/-- The polarized Hessian symbol of the Einstein `ΓΓ` action at the Minkowski metric (the paper's
`j_b⁻¹ P_b(ξ)(U, W)`, `j_b = 1`):
`⟨U_ξ, W_ξ⟩_b − ½ q ⟨U, W⟩_b − ½ U_ξξ tr W − ½ W_ξξ tr U + ½ q tr U tr W`. -/
def Pform (ξ : Cov m) (U W : Mat m) : ℝ :=
  bdot (contr U ξ) (contr W ξ) - qb ξ * ipb U W / 2 - bdot ξ (contr U ξ) * trb W / 2
    - bdot ξ (contr W ξ) * trb U / 2 + qb ξ * trb U * trb W / 2

/-- The Hessian operator `P_b(ξ) U`, a contravariant tensor characterized by
`frob W (Pop ξ U) = Pform ξ U W` for symmetric `W` (advertised in `gammaGamma_polarization`). -/
def Pop (ξ : Cov m) (U : Mat m) : Mat m := Matrix.of fun d c =>
  η d * η c * ((ξ d * contr U ξ c + ξ c * contr U ξ d) / 2 - qb ξ * U d c / 2
      - trb U * ξ d * ξ c / 2)
    + (qb ξ * trb U - bdot ξ (contr U ξ)) / 2 * (if d = c then η d else 0)

/-- The directional `ξ`-derivative `(ζ·∂_ξ P_b)(ξ)(U, W)` of the symbol, written explicitly (the
advertised theorem `null_kernel_derivative` proves that it is the derivative of
`t ↦ Pform (ξ + t • ζ)` at `t = 0`). -/
def dP (ξ ζ : Cov m) (U W : Mat m) : ℝ :=
  bdot (contr U ζ) (contr W ξ) + bdot (contr U ξ) (contr W ζ) - bdot ξ ζ * ipb U W
    - (bdot ζ (contr U ξ) + bdot ξ (contr U ζ)) * trb W / 2
    - (bdot ζ (contr W ξ) + bdot ξ (contr W ζ)) * trb U / 2 + bdot ξ ζ * trb U * trb W

/-- Index raising `X ↦ X^♯♯`, `(raise X)_ac = η_a η_c X_ac`. -/
def raise (X : Mat m) : Mat m := Matrix.of fun a c => η a * η c * X a c

/-- The covariant Minkowski metric `b = diag η` as a matrix. -/
def bmat : Mat m := Matrix.of fun a c => if a = c then η a else 0

/-- The linearized Ricci symbol: `2 Ric'_b(ξ)U = q U + tr_b U ξ⊗ξ − ξ⊗U_ξ − U_ξ⊗ξ`. -/
def Ric (ξ : Cov m) (U : Mat m) : Mat m := Matrix.of fun a c =>
  (qb ξ * U a c + trb U * ξ a * ξ c - ξ a * contr U ξ c - contr U ξ a * ξ c) / 2

/-- Trace reversal `X ↦ X − ½ (tr_b X) b`. -/
def trRev (X : Mat m) : Mat m := X - (trb X / 2) • bmat

/-- The inverse of trace reversal, `X ↦ X − (tr_b X)/(m − 2) · b` (valid for `m ≠ 2`). -/
def trRevInv (X : Mat m) : Mat m := X - (trb X / ((m : ℝ) - 2)) • bmat

/-- The gauge vector of the paper's `(M4)` with timelike `T = ∂_0`:
`V = U(T, ·)/ξ(T) − ξ U(T, T)/(2 ξ(T)²)`. -/
def Vg (ξ : Cov m) (U : Mat m) : Cov m := fun c => U 0 c / ξ 0 - ξ c * U 0 0 / (2 * ξ 0 ^ 2)

/-- The transverse part `U° = U − ξ ⊙ V` of `(M4)`; for `ξ 0 ≠ 0` its time row and column vanish. -/
def Ucirc (ξ : Cov m) (U : Mat m) : Mat m := U - sym ξ (Vg ξ U)

/-- The frozen Christoffel symbol `Γ^c_{ad} = ½ b^{ce}(∂_a g_{ed} + ∂_d g_{ea} − ∂_e g_{ad})` after
the substitution `∂_α g_{cd} ↦ ξ_α U_{cd}`. -/
def Chr (ξ : Cov m) (U : Mat m) (c a d : Fin m) : ℝ :=
  η c * (ξ a * U c d + ξ d * U c a - ξ c * U a d) / 2

/-- The first-derivative Einstein density `j_b g^{ab}(Γ^c_{ad} Γ^d_{bc} − Γ^c_{ab} Γ^d_{cd})` at
`g = b` (`j_b = 1`), with frozen Christoffel symbols `Chr ξ U`. -/
def ggDensity (ξ : Cov m) (U : Mat m) : ℝ :=
  ∑ a, η a * ((∑ c, ∑ d, Chr ξ U c a d * Chr ξ U d a c)
    - ∑ c, Chr ξ U c a a * ∑ d, Chr ξ U d c d)

/-- The null covector `ξ = (1, 1, 0, 0)` in dimension `m = 4`. -/
def ξ4 : Cov 4 := ![1, 1, 0, 0]

end ActionHessian

/-! ## Euclidean gauge projection (library module `ProjectedRicci`) -/

section ProjectedRicci

open Finset Filter Topology

variable {m : ℕ} [NeZero m]

/-- The Euclidean dot product `Σ_i x_i y_i`. -/
def edot (x y : Cov m) : ℝ := ∑ i, x i * y i
/-- The Euclidean squared norm `|ξ|²`. -/
def nsq (x : Cov m) : ℝ := edot x x
/-- The Euclidean contraction `(Uξ)_a = Σ_c U_ac ξ_c`. -/
def emv (U : Mat m) (x : Cov m) : Cov m := fun a => ∑ c, U a c * x c

/-- The gauge-vector recovery `v = |ξ|⁻²(Uξ − ½|ξ|⁻²(ξ·Uξ) ξ)` (normal equations). -/
def vRec (ξ : Cov m) (U : Mat m) : Cov m :=
  (nsq ξ)⁻¹ • (emv U ξ - (edot ξ (emv U ξ) / (2 * nsq ξ)) • ξ)

/-- The Euclidean gauge projection `G_ξ U = ξ ⊙ vRec ξ U` onto `𝒢_ξ = {ξ ⊙ v}`. -/
def Gproj (ξ : Cov m) (U : Mat m) : Mat m := sym ξ (vRec ξ U)

/-- The complementary projection `R_ξ = 1 − G_ξ`. -/
def Rproj (ξ : Cov m) (U : Mat m) : Mat m := U - Gproj ξ U

end ProjectedRicci

/-! ## Trilinear forms and the reduced subprincipal form (library module `SubprincipalIdeal`) -/

section SubprincipalIdeal

open Finset

variable {m : ℕ} [NeZero m]

/-- Real-valued functions of three two-tensors (the slots `U₁, U₂, U₃` of the cubic). -/
abbrev Tri (m : ℕ) := Mat m → Mat m → Mat m → ℝ

/-- The infinitesimal Lorentz variation `δ_B U = a ⊙ U_c − c ⊙ U_a` generated by
`Bᵀ = a ⊗ c♯ − c ⊗ a♯`. -/
def lvar (a c : Cov m) (U : Mat m) : Mat m := sym a (contr U c) - sym c (contr U a)

/-- The reduced off-diagonal form of the paper's `(M15)`:
`Ψ(U₁, U₂, U₃) = σ · (−½) (v·∂_ξ P_b)(n)(U₂, U₃)` with `v = U₁(n♯, ·)`. -/
def PsiRed (n : Cov m) (σ : ℝ) : Tri m := fun U₁ U₂ U₃ =>
  σ * (-(1 / 2)) * dP n (contr U₁ n) U₂ U₃

end SubprincipalIdeal

/-! ## The negative controls of Section 6.4 (library module `Counterexamples`) -/

section Counterexamples

open Finset Filter Topology MvPolynomial

namespace Control1

/-- `s = √2 / 2 = 1/√2`. -/
def s : ℝ := Real.sqrt 2 / 2

/-- The long-wave null covector `e = (1, 1, 0, 0)/√2`. -/
def e : Cov 4 := ![s, s, 0, 0]
/-- The short-wave null covector `n = (1, 0, 1, 0)/√2`. -/
def n : Cov 4 := ![s, 0, s, 0]
/-- The long-wave polarization `H = diag(0, 0, 1, −1)`. -/
def H : Mat 4 := !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, -1]
/-- The short-wave polarization `E = diag(0, 1, 0, −1)`. -/
def E : Mat 4 := !![0, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, -1]

end Control1

namespace Control2

variable (t : ℝ)

/-- The spatial covector `a = t dx²`. -/
def a : Cov 4 := ![0, 0, t, 0]
/-- The spatial covector `b₀ = dx¹`. -/
def b₀ : Cov 4 := ![0, 1, 0, 0]
/-- The high frequency `c = a + b₀`. -/
def c : Cov 4 := a t + b₀
/-- The covector `dx²`. -/
def dx2 : Cov 4 := ![0, 0, 1, 0]
/-- The tensor `W = c ⊙ dx²`, pure gauge for `c`. -/
def W : Mat 4 := sym (c t) dx2

end Control2

namespace Control3

/-- The distribution `H₄(∂_z)δ₀ : P ↦ (∂₁⁴ − 6 ∂₁²∂₂² + ∂₂⁴) P (0)` on real polynomials in two
variables `z₁ = X 0`, `z₂ = X 1`. -/
def H4 (P : MvPolynomial (Fin 2) ℝ) : ℝ :=
  eval 0 ((pderiv 0)^[4] P) - 6 * eval 0 ((pderiv 0)^[2] ((pderiv 1)^[2] P))
    + eval 0 ((pderiv 1)^[4] P)

end Control3

end Counterexamples

/-! ## The `ε`–`N` limsup bound (library module `MultiscaleLimits`) -/

section MultiscaleLimits

open Filter Topology

/-- `limsup_{i→∞} x_i ≤ c`, in `ε`–`N` form: for every `ε > 0`, eventually `x i ≤ c + ε`. -/
def LimsupLE (x : ℕ → ℝ) (c : ℝ) : Prop := ∀ ε > 0, ∀ᶠ i in atTop, x i ≤ c + ε

end MultiscaleLimits

/-! ## Mathlib-only formulations of the covariance ideal and the flat-band hypotheses -/

namespace Spec

section Ideal

variable {m : ℕ} [NeZero m]

/-- The relation `𝒥₁`: forms factoring through `P_b(e) U₁` by a trilinear map. -/
def IdealJ₁ (e : Cov m) (F : Tri m) : Prop :=
  ∃ Θ : Mat m →ₗ[ℝ] Mat m →ₗ[ℝ] Mat m →ₗ[ℝ] ℝ, ∀ U₁ U₂ U₃, F U₁ U₂ U₃ = Θ (Pop e U₁) U₂ U₃

/-- The relation `𝒥₂`: forms factoring through `P_b(n) U₂` by a trilinear map. -/
def IdealJ₂ (n : Cov m) (F : Tri m) : Prop :=
  ∃ Θ : Mat m →ₗ[ℝ] Mat m →ₗ[ℝ] Mat m →ₗ[ℝ] ℝ, ∀ U₁ U₂ U₃, F U₁ U₂ U₃ = Θ U₁ (Pop n U₂) U₃

/-- The relation `𝒥₃`: forms factoring through `P_b(n) U₃` by a trilinear map. -/
def IdealJ₃ (n : Cov m) (F : Tri m) : Prop :=
  ∃ Θ : Mat m →ₗ[ℝ] Mat m →ₗ[ℝ] Mat m →ₗ[ℝ] ℝ, ∀ U₁ U₂ U₃, F U₁ U₂ U₃ = Θ U₁ U₂ (Pop n U₃)

/-- The relation `𝒥₄`: mixed-test forms `X(U₁) · (e·∂_ξ P_b)(n)(U₂, U₃)` with `X` linear. -/
def IdealJ₄ (e n : Cov m) (F : Tri m) : Prop :=
  ∃ X : Mat m →ₗ[ℝ] ℝ, ∀ U₁ U₂ U₃, F U₁ U₂ U₃ = X U₁ * dP n e U₂ U₃

/-- Membership in the covariance ideal `𝒥₁ + 𝒥₂ + 𝒥₃ + 𝒥₄`, as forms on symmetric tensors. -/
def InCovarianceIdeal (e n : Cov m) (Ψ : Tri m) : Prop :=
  ∃ F₁ F₂ F₃ F₄ : Tri m, IdealJ₁ e F₁ ∧ IdealJ₂ n F₂ ∧ IdealJ₃ n F₃ ∧ IdealJ₄ e n F₄ ∧
    ∀ U₁ U₂ U₃, IsSymmM U₁ → IsSymmM U₂ → IsSymmM U₃ →
      Ψ U₁ U₂ U₃ = F₁ U₁ U₂ U₃ + F₂ U₁ U₂ U₃ + F₃ U₁ U₂ U₃ + F₄ U₁ U₂ U₃

end Ideal

section Flat

open Filter Topology

/-- The flat-lemma band estimates (conclusions of the paper's propositions for comparable bands,
the separated split `(BA1)`, off-diagonal ideal vanishing, and the diagonal cap bound), for a flat
cubic `I`, comparable part `Comp i K`, off-diagonal part `Off i K δ`, diagonal collar
`Diag i K δ`, and constants `Ccomp K`, `Cdir`, `Cdiag`, in dimension `m` with exponent `q`. -/
def FlatBandEstimates (m : ℕ) (q : ℝ) (I : ℕ → ℝ) (Comp : ℕ → ℕ → ℝ)
    (Off Diag : ℕ → ℕ → ℝ → ℝ) (Ccomp : ℕ → ℝ) (Cdir Cdiag : ℝ) : Prop :=
  (∀ K, 8 ≤ K → ∀ δ, 0 < δ → δ ≤ 1 →
    LimsupLE (fun i => |Comp i K|) (Ccomp K * δ ^ (2 - ((m : ℝ) - 1) / (q - 2)))) ∧
  (∀ K, 8 ≤ K → ∀ δ, 0 < δ → δ ≤ 1 →
    LimsupLE (fun i => |I i - Comp i K - (Off i K δ + Diag i K δ)|) (Cdir * (1 / 2) ^ K)) ∧
  (∀ δ, 0 < δ → δ ≤ 1 → ∀ ε > 0, ∃ K₀ : ℕ, ∀ K ≥ K₀,
    LimsupLE (fun i => |Off i K δ|) ε) ∧
  (∀ K δ, 0 < δ → δ ≤ 1 → 8 * (1 / 2 : ℝ) ^ K ≤ δ → ∀ i,
    |Diag i K δ| ≤ Cdiag * δ ^ (1 - ((m : ℝ) - 1) / (q - 2)))

end Flat

end Spec

/-! ## Advertised theorems -/

namespace Main

section Algebra

open Finset Filter Topology Asymptotics

variable {m : ℕ} [NeZero m]

/-- **Lemma 2 / `(M3)`.** Substituting `∂_α g_cd ↦ ξ_α U_cd` into the Einstein `ΓΓ` density gives
`½ P_b(ξ)(U, U)` for symmetric `U`; the polarized symbol is symmetric; the operator `Pop` represents
it under the Frobenius pairing; and it annihilates the gauge tensors `ξ ⊙ v`. -/
theorem gammaGamma_polarization (ξ : Cov m) :
    (∀ U : Mat m, IsSymmM U → ggDensity ξ U = Pform ξ U U / 2) ∧
    (∀ U W : Mat m, Pform ξ U W = Pform ξ W U) ∧
    (∀ U W : Mat m, IsSymmM W → frob W (Pop ξ U) = Pform ξ U W) ∧
    (∀ v : Cov m, Pop ξ (sym ξ v) = 0) := by
  sorry

/-- **Hessian = trace-reversed linearized Ricci.** `P_b(ξ) U = −(Ric'_b(ξ)U − ½ tr_b Ric'_b(ξ)U · b)^♯♯`,
and for `m ≠ 2` the linearized Ricci symbol is recovered linearly from `P_b(ξ) U`. -/
theorem hessian_eq_neg_raise_trRev_ricci (ξ : Cov m) (U : Mat m) :
    Pop ξ U = -raise (trRev (Ric ξ U)) ∧
    ((m : ℝ) ≠ 2 → Ric ξ U = -trRevInv (raise (Pop ξ U))) := by
  sorry

/-- **Off-cone kernel.** For `m ≠ 2` and a non-null covector `ξ` (`q_b(ξ) ≠ 0`), the kernel of
`P_b(ξ)` is exactly the gauge space `𝒢_ξ = {ξ ⊙ v}`. -/
theorem kernel_offcone_iff (hm : (m : ℝ) ≠ 2) {ξ : Cov m} (hq : qb ξ ≠ 0) (U : Mat m) :
    Pop ξ U = 0 ↔ ∃ v : Cov m, U = sym ξ v := by
  sorry

/-- **Null kernel and `(M5)`.** `dP ξ ζ` is the derivative of `t ↦ P_b(ξ + tζ)` at `t = 0`. At a
nonzero null covector `ξ` (`m ≠ 2`), for symmetric `U, W` in `ker P_b(ξ)`, the transverse part
`U°` of `(M4)` is trace-free and `ξ`-transverse, and
`(ζ·∂_ξ P_b)(ξ)(U, W) = −½ (2 b⁻¹(ξ, ζ)) ⟨U°, W°⟩_b`. -/
theorem null_kernel_derivative (hm : (m : ℝ) ≠ 2) {ξ : Cov m} (hq : qb ξ = 0) (hξ : ξ ≠ 0)
    {U W : Mat m} (hU : IsSymmM U) (hW : IsSymmM W) (hPU : Pop ξ U = 0) (hPW : Pop ξ W = 0)
    (ζ : Cov m) :
    HasDerivAt (fun t : ℝ => Pform (ξ + t • ζ) U W) (dP ξ ζ U W) 0 ∧
    trb (Ucirc ξ U) = 0 ∧ contr (Ucirc ξ U) ξ = 0 ∧
    dP ξ ζ U W = -(1 / 2) * (2 * bdot ξ ζ) * ipb (Ucirc ξ U) (Ucirc ξ W) := by
  sorry

/-- **Positive transverse screen norm.** If `ξ 0 ≠ 0` and `U` is symmetric, then
`⟨U°, U°⟩_b ≥ 0`, with equality exactly when `U` is pure gauge `ξ ⊙ v`. -/
theorem transverse_norm_nonneg_eq_zero_iff {ξ : Cov m} (h0 : ξ 0 ≠ 0) {U : Mat m}
    (hU : IsSymmM U) :
    0 ≤ ipb (Ucirc ξ U) (Ucirc ξ U) ∧
    (ipb (Ucirc ξ U) (Ucirc ξ U) = 0 ↔ ∃ v : Cov m, U = sym ξ v) := by
  sorry

/-- **Projected Ricci identity (Proposition 22, Step 2).** For `ξ ≠ 0`,
`2 R_ξ Ric'_b(ξ) U = q_b(ξ) R_ξ U`; `R_ξ` kills exactly the gauge space, and for symmetric `U` the
image `R_ξ U` is Frobenius-orthogonal to `𝒢_ξ`. -/
theorem projected_ricci_identity {ξ : Cov m} (hξ : ξ ≠ 0) (U : Mat m) :
    (2 : ℝ) • Rproj ξ (Ric ξ U) = qb ξ • Rproj ξ U ∧
    (Rproj ξ U = 0 ↔ ∃ v : Cov m, U = sym ξ v) ∧
    (IsSymmM U → ∀ w : Cov m, frob (Rproj ξ U) (sym ξ w) = 0) := by
  sorry

/-- **No-division transfer.** For `m ≠ 2` and `ξ ≠ 0`, if `P_b(ξ) U_i → 0` along any filter, then
`q_b(ξ) R_ξ U_i → 0` (no division by `q_b(ξ)` is involved). -/
theorem tendsto_q_Rproj_of_tendsto_Pop (hm : (m : ℝ) ≠ 2) {ξ : Cov m} (hξ : ξ ≠ 0)
    {ι : Type*} {l : Filter ι} {U : ι → Mat m}
    (hP : Tendsto (fun i => Pop ξ (U i)) l (𝓝 0)) :
    Tendsto (fun i => qb ξ • Rproj ξ (U i)) l (𝓝 0) := by
  sorry

/-- **Collinearity of null triangles (Proposition 22, Step 4).** Three null covectors with
`ξ₁ + ξ₂ + ξ₃ = 0` are all multiples of a single null covector `l`. -/
theorem null_triangle_collinear {ξ₁ ξ₂ ξ₃ : Cov m} (h₁ : qb ξ₁ = 0) (h₂ : qb ξ₂ = 0)
    (h₃ : qb ξ₃ = 0) (hs : ξ₁ + ξ₂ + ξ₃ = 0) :
    ∃ l : Cov m, qb l = 0 ∧ ∃ c₁ c₂ c₃ : ℝ, ξ₁ = c₁ • l ∧ ξ₂ = c₂ • l ∧ ξ₃ = c₃ • l := by
  sorry

/-- **Antipodal second-order cancellation.** If `a₁` is odd, positively `1`-homogeneous and `C²`
at `l`, then subtracting the linear symbol `L = D a₁(l)` leaves a remainder that is
`O(‖ξ − l‖²)` near `l` and `O(‖ξ + l‖²)` near `−l` (the norm is Mathlib's sup norm on
`Fin m → ℝ`, equivalent to the Euclidean norm). -/
theorem antipodal_second_order {a₁ : Cov m → ℝ} {l : Cov m}
    (hodd : ∀ x, a₁ (-x) = -a₁ x) (hhom : ∀ t : ℝ, 0 < t → ∀ x, a₁ (t • x) = t * a₁ x)
    (hc : ContDiffAt ℝ 2 a₁ l) :
    (fun x => a₁ x - fderiv ℝ a₁ l x) =O[𝓝 l] (fun x => ‖x - l‖ ^ 2) ∧
    (fun x => a₁ x - fderiv ℝ a₁ l x) =O[𝓝 (-l)] (fun x => ‖x + l‖ ^ 2) := by
  sorry

/-- **Infinitesimal Lorentz identity.** For symmetric `U, W`,
`b⁻¹(c,n) (a·∂_ξ P_b)(n)(U,W) − b⁻¹(a,n) (c·∂_ξ P_b)(n)(U,W)` equals an explicit element of
`𝒥₂ + 𝒥₃`, namely `−⟨δ_B U, P_b(n) W⟩_F − ⟨δ_B W, P_b(n) U⟩_F`. -/
theorem lorentz_identity (a c n : Cov m) {U W : Mat m} (hU : IsSymmM U) (hW : IsSymmM W) :
    bdot c n * dP n a U W - bdot a n * dP n c U W
      = -frob (lvar a c U) (Pop n W) - frob (lvar a c W) (Pop n U) := by
  sorry

/-- **Lemma 31 (covariance ideal).** For `m ≠ 2`, on each of the three off-diagonal regions
`b⁻¹(e, n) ≠ 0`, `q_b(n) ≠ 0`, `q_b(e) ≠ 0`, the reduced form
`Ψ = σ · (−½)(v·∂_ξ P_b)(n)`, `v = U₁(n♯, ·)`, lies in `𝒥₁ + 𝒥₂ + 𝒥₃ + 𝒥₄`. -/
theorem psi_mem_covariance_ideal (hm : (m : ℝ) ≠ 2) (e n : Cov m) (σ : ℝ)
    (hreg : bdot e n ≠ 0 ∨ qb n ≠ 0 ∨ qb e ≠ 0) :
    Spec.InCovarianceIdeal e n (PsiRed n σ) := by
  sorry

end Algebra

section Four

open Filter Topology MvPolynomial

/-- **Null kernel dimension in `m = 4`.** At the null covector `ξ = (1, 1, 0, 0)`, the symmetric
part of `ker P_b(ξ)` is a six-dimensional subspace (four gauge directions plus two transverse
trace-free polarizations). -/
theorem null_kernel_finrank_six :
    qb ξ4 = 0 ∧ ∃ S : Submodule ℝ (Mat 4),
      (S : Set (Mat 4)) = {U | IsSymmM U ∧ Pop ξ4 U = 0} ∧ Module.finrank ℝ S = 6 := by
  sorry

/-- **Control 1 (nonparallel three-wave beat), algebra.** `e` and `n` are null with
`b⁻¹(e, n) = −½`; `H ∈ ker P_b(e)` and `E ∈ ker P_b(n)`; the mixed-test beat pairing
`(e·∂_ξ P_b)(n)(E, E)` equals `1`, and the reduced `(M15)` pairing equals `σ/2`. -/
theorem control1_beat :
    qb Control1.e = 0 ∧ qb Control1.n = 0 ∧ bdot Control1.e Control1.n = -(1 / 2) ∧
    Pop Control1.e Control1.H = 0 ∧ Pop Control1.n Control1.E = 0 ∧
    dP Control1.n Control1.e Control1.E Control1.E = 1 ∧
    ∀ σ : ℝ, PsiRed Control1.n σ Control1.H Control1.E Control1.E = σ / 2 := by
  sorry

/-- **Control 1, asymptotics.** Along `0 ≤ L_k ≤ N_k` with `L_k → ∞` and `L_k / N_k → 0`, every
entry of the normalized exact symbol `|P_b(N_k n + L_k e) E| / |N_k n + L_k e|²` tends to `0`,
while the unnormalized `(1, 2)` entry divided by `N_k` tends to `∞`. -/
theorem control1_limits {N L : ℕ → ℝ} (hNpos : ∀ k, 0 < N k) (hLpos : ∀ k, 0 ≤ L k)
    (hLN : ∀ k, L k ≤ N k) (hL : Tendsto L atTop atTop)
    (hratio : Tendsto (fun k => L k / N k) atTop (𝓝 0)) :
    (∀ i j, Tendsto (fun k => |Pop (N k • Control1.n + L k • Control1.e) Control1.E i j| /
      nsq (N k • Control1.n + L k • Control1.e)) atTop (𝓝 0)) ∧
    Tendsto (fun k => |Pop (N k • Control1.n + L k • Control1.e) Control1.E 1 2| / N k)
      atTop atTop := by
  sorry

/-- **Control 2 (fixed-gap failure of high-slot kernel transfer).** `W = c ⊙ dx²` is pure gauge
for `c = b₀ + t dx²`, yet `P_b(b₀) W = t · P_b(b₀)(dx² ⊙ dx²)`, which is nonzero for `t ≠ 0`. -/
theorem control2_gap (t : ℝ) :
    Pop (Control2.c t) (Control2.W t) = 0 ∧
    Pop Control2.b₀ (Control2.W t) = t • Pop Control2.b₀ (sym Control2.dx2 Control2.dx2) ∧
    (t ≠ 0 → Pop Control2.b₀ (Control2.W t) ≠ 0) := by
  sorry

/-- **Control 3 (`H₄(∂_z)δ₀`).** `H₄(∂_z)δ₀` annihilates the whole ideal generated by
`|z|² = z₁² + z₂²`, yet `H₄((z₁² − z₂²)²) = 96 ≠ 0`. -/
theorem control3_H4 :
    (∀ Q : MvPolynomial (Fin 2) ℝ, Control3.H4 ((X 0 ^ 2 + X 1 ^ 2) * Q) = 0) ∧
    Control3.H4 ((X 0 ^ 2 - X 1 ^ 2) ^ 2) = 96 := by
  sorry

end Four

section Limits

open Filter Topology

/-- **Flat lemma limit.** If the flat-band estimates hold (`m ≥ 1`, `q > m + 1`), then taking
`i → ∞`, then the gap `K → ∞` at fixed cap scale `δ`, then `δ ↓ 0`, forces `I_i → 0`. -/
theorem flat_band_limit {m : ℕ} {q : ℝ} (hm : 1 ≤ m) (hq : (m : ℝ) + 1 < q)
    (I : ℕ → ℝ) (Comp : ℕ → ℕ → ℝ) (Off Diag : ℕ → ℕ → ℝ → ℝ) (Ccomp : ℕ → ℝ) (Cdir Cdiag : ℝ)
    (h : Spec.FlatBandEstimates m q I Comp Off Diag Ccomp Cdir Cdiag) :
    Tendsto I atTop (𝓝 0) := by
  sorry

/-- **Four-parameter limit order (abstract assembly).** For `m ≥ 4`, `p > 3`, `q > m + 1`: suppose
the localized cubic splits, with error `C_bad D^{3/p−1} + C_freeze(D) ρ`, into a good-ball part
`GB D ρ i` at bad-ball threshold `D` (the paper's `Υ`) and radius `ρ`; and suppose every diagonal
good-ball sequence (`ρ_k → 0`, `i_k → ∞` past a threshold) has a subsequence dominated by a flat
cubic satisfying the flat-band estimates. Then `Cubic_i → 0`. The limits are taken in the order
`i → ∞`, then `K → ∞`, then `δ ↓ 0`, then `D → ∞`. -/
theorem cubic_tendsto_zero {m : ℕ} {p q : ℝ} (hm : 4 ≤ m) (hp : 3 < p) (hq : (m : ℝ) + 1 < q)
    (Cubic : ℕ → ℝ) (GB : ℝ → ℝ → ℕ → ℝ) (Cbad : ℝ) (Cfreeze : ℝ → ℝ)
    (ball_split : ∀ D > 0, ∀ ρ > 0,
      LimsupLE (fun i => |Cubic i| - |GB D ρ i|) (Cbad * D ^ (3 / p - 1) + Cfreeze D * ρ))
    (good_ball_flat : ∀ D > 0, ∃ Nthr : ℝ → ℕ, ∀ (ρ : ℕ → ℝ) (i : ℕ → ℕ), (∀ k, 0 < ρ k) →
      Tendsto ρ atTop (𝓝 0) → (∀ k, Nthr (ρ k) ≤ i k) → Tendsto i atTop atTop →
      ∃ (φ : ℕ → ℕ) (I : ℕ → ℝ) (Comp : ℕ → ℕ → ℝ) (Off Diag : ℕ → ℕ → ℝ → ℝ)
        (Ccomp : ℕ → ℝ) (Cdir Cdiag C : ℝ),
        Spec.FlatBandEstimates m q I Comp Off Diag Ccomp Cdir Cdiag ∧ StrictMono φ ∧
        ∀ k, |GB D (ρ (φ k)) (i (φ k))| ≤ C * |I k|) :
    Tendsto Cubic atTop (𝓝 0) := by
  sorry

end Limits

end Main

end VacuumTransport

end
