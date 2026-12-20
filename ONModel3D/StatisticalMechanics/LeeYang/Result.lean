module

public import ONModel3D.StatisticalMechanics.LeeYang.Comparison

/-! Finite ferromagnetic graphs with arbitrary real fields off one axis
and nonpositive diagonal quadratic terms off the same axis. This is
the component comparison used in continuity/last-axis.md, lines 22–34,
before the limit fixing the projection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LeeYang

open Filter
open scoped Topology

open MvPolynomial MeasureTheory

variable {I : Type*} {N : ℕ+} {a : Fin N} {x v b : Axis I N → ℝ}

variable [Fintype I] {H G : (I → Spin N) → ℝ} {f g : I → ℝ} {c : Fin N → ℝ} {τ : ℝ}

open scoped InnerProductSpace

theorem abs_covariance_le {E : Type*} [Fintype E] (u v : E → I)
    {J : E → ℝ} (hJ : ∀ e, 0 ≤ J e)
    (h : I → Fin N → ℝ) {A : I → Fin N → ℝ} (hA : ∀ i k, 0 ≤ A i k)
    (ha : ∀ i, A i a = 0) {j : Fin N} (haj : a ≠ j)
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) :
    let Φ (σ : I → Spin N) := linearField a h σ +
      (∑ e, J e * ⟪(σ (u e)).val,(σ (v e)).val⟫_ℝ) -
        ∑ i, ∑ k, A i k * (bias i k σ)^2
    |covariance Φ (projection f j) (projection g j)| ≤
      covariance Φ (projection f a) (projection g a) := by
  have he := (admits_field a h).edges Finset.univ u v (J := J) (fun e _ => hJ e)
  exact (he.pins hA ha).abs_covariance_le haj hf hg

end QFTModel.ONModel3D.StatisticalMechanics.LeeYang
end
