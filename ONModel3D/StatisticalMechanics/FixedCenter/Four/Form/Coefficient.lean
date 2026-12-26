module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Form.Second
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Pivot.Regular

/-! Smoothness and the second variation specialized to the two-path functionals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Form

open MeasureTheory Moderate Elliptic

variable {T : Type} [Fintype T] [AddCommGroup T] [DecidableEq T] {N : ℕ+}
  {β : ℝ} (hβ : 0 ≤ β) (p : Site →+ T) (a b : Fin N) (s h : ℝ) (c : Fin N)
  (S : Finset T) (w : T → ℝ)

omit [Fintype T] [AddCommGroup T] [DecidableEq T] in
theorem continuous_observed :
    Continuous (fun y : Vertex T → SpinSpace N => fun t : T => y (.inr t) c) :=
  continuous_pi fun t => (EuclideanSpace.proj c).continuous.comp (continuous_apply (Sum.inr t))

include hβ

theorem q_c2 (i j : S) : ContDiff ℝ 2 (q β p a b s h c S w i j) :=
  sample_smooth S (Wick.bridge_lens (h := Pivot.u a h) (Pivot.J_nonneg hβ p) b
    (Pivot.lift w) (.inr i) (.inr j)) (Pivot.g_smooth β p a b s h).continuous
    (continuous_observed c)

theorem term_q (ψ : (S → ℝ) → ℝ) (ξ : S → ℝ) (i j : S) :
    let v (k : S) := D k ψ ξ
    let d (k : S) := D k (D k ψ) ξ
    let f := Pivot.f β p a b s h c S ξ
    let α (k : S) (y : Vertex T → SpinSpace N) := (ξ k - y (.inr k) c) * v k - d k
    Divergence.term (q β p a b s h c S w i j) i j ψ ξ =
      Bridge.M (Pivot.J β p) (Pivot.u a h)
        (fun y => f y * (α i y * α j y - if i = j then v i ^ 2 else 0)) b
        (Pivot.lift w) (.inr i) (.inr j) :=
  term_eq S (Wick.bridge_lens (h := Pivot.u a h) (Pivot.J_nonneg hβ p) b
    (Pivot.lift w) (.inr i) (.inr j)) (Pivot.g_smooth β p a b s h).continuous
    (continuous_observed c) ψ ξ i j

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Form
end
