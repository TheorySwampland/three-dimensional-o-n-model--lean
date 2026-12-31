module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant.Reference
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Moment.Comparison

/-! Move the central prediction into the reference of the remote bound.
One estimate on the original fourfold free cube suffices simultaneously
for the infinite law and the finite volume used by the remote test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant

open PhaseDiagram Direction Filter Synchronous
open Decay.Tensor (corner)
open QuantumFieldTheory.SpinField
open Planar.Scaling.Thermal.Heated.Rigid.Truncate (high)
open MeasureTheory

def Predictable (β : ℝ) (R : ℕ → ℕ) (X : ℕ → Reading) : Prop :=
  ∀ p : ℕ, 128 ≤ p → ∀ᶠ J : ℕ in atTop, ∃ D : ℝ,
    ∀ᶠ i in atTop, high β p (X i) (R i/J) ≤ D

variable {F : ℕ → Frame} {R d : ℕ → ℕ} {X : ℕ → Reading} {β A : ℝ} {r₀ : ℕ}

theorem Shifted.moments (h : Shifted F R d X) (hr : Tendsto R atTop atTop)
    (hc : Moment.Control β r₀ A) {p B J : ℕ} {D : ℝ} {y : Point}
    (hp : 1 ≤ p) (hB : ‖y‖ + 6 ≤ B) (hJ : 1 ≤ J)
    (hd : ∀ᶠ i in atTop, high β p (X i) (R i/J) ≤ D) :
    ∀ᶠ i in atTop, ∀ Λ : Finset Site, box (B*R i) ⊆ Λ →
      (∫ σ, |predict β (Grid.interior (R i) J y) ((F i).X y) σ|^p
        ∂(XY.freeLaw β Λ).toMeasure) ≤ (A*D)^p ∧
      (∫ σ, |predict β (Grid.interior (R i) J y) ((F i).X y) σ|^p
        ∂(XY.freeState β).toMeasure) ≤ (A*D)^p := by
  filter_upwards [h.localize hr hJ, h.move, hd, hr.eventually_ge_atTop 1,
    (Grid.radius_grows hr hJ).eventually_ge_atTop r₀] with i hi hm hD hR hi' Λ hΛ
  rw [hm, Grid.interior, ← Reverse.moment_pow _ _ hp, ← Reverse.moment_pow _ _ hp]
  have hb := mul_le_mul_of_nonneg_left hD (zero_le_one.trans hc.cost)
  have h₁ := hc.predict_finite hi' hp hi ((Grid.reference_inside hB hJ hR).trans hΛ)
  have h₂ := hc.predict_infinite (corner (R i) y) hi' hp hi
  exact ⟨pow_le_pow_left₀ ENNReal.toReal_nonneg (h₁.trans hb) _,
    pow_le_pow_left₀ ENNReal.toReal_nonneg (h₂.trans hb) _⟩

theorem Shifted.local (h : Shifted F R d X) (hr : Tendsto R atTop atTop)
    (hc : Moment.Control β r₀ A) (he : Remote β F R)
    (hp : Predictable β R X) (y : Point) : Local β F R y := by
  filter_upwards [he.bound, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
    (‖y‖ + 6)] with B hb hB
  obtain ⟨n,C,hn,hC,ht⟩ := hb
  filter_upwards [hp (2*n) (by omega), eventually_ge_atTop 1] with J hj hJ
  obtain ⟨D,hD⟩ := hj
  refine ⟨n,C,(A*D)^(2*n),by omega,hC,?_⟩
  filter_upwards [ht, hr.eventually_ge_atTop J, h.inside hr hJ y, he.exterior hr hJ y,
    h.moments hr hc (by omega : 1 ≤ 2*n) hB hJ hD] with i hi hR hX hY hm
  obtain ⟨Λ,hΛ,hu⟩ := hi
  have hsub := (subset_neighborhood _).trans
    (Grid.interior_inside (by linarith only [hB] : ‖y‖ + 4 ≤ B) hJ hR)
  exact ⟨Λ,hΛ,hX.mono (Finset.coe_subset.mpr hsub),hY,(hm Λ hΛ).1,(hm Λ hΛ).2,hu⟩

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant
end
