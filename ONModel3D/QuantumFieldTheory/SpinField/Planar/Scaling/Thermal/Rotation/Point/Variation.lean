module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Displacement
import ONModel3D.QuantumFieldTheory.SpinField.Critical.GridDecay

/-! Uniform off-diagonal approximation in a row-dependent field
unit bounded by the row's own box unit. The physical neighborhood
depends only on the comparison constant, displacement and error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat

open Critical Filter MeasureTheory NonGaussian StatisticalMechanics.PhaseDiagram QFTInfra.Foundation
open Stress (position)
open FirstZero.Ball (RealWord)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (IsUnitBumpAt)
open scoped Topology

variable {P : FieldLaw 2} {S : LatticeFamily}
  {a : ℕ → Spacing} {ρ : ℕ → ProbabilityMeasure (SpinConfiguration 2)}
  {z : ℕ → Spacing → Spacing} {x : ℕ → Site} {X : Point 2} {D ε : ℝ}

/-- Squared field multipliers bounded by the corresponding squared
box units. This allows a different spin law at each index. -/
def BoxBound (ρ : ℕ → ProbabilityMeasure (SpinConfiguration 2)) (a : ℕ → Spacing)
    (z : ℕ → Spacing → Spacing) (D : ℝ) : Prop :=
  ∀ᶠ j in atTop, ∃ h : Mesh.Input (ρ j),
    (z j (a j)).val ^ 2 ≤ D * (varianceUnit _ h.positive.twoPoint_nonneg (a j)).val ^ 2

private def cap (D t : ℝ) : ℝ := D * (gridDecayConstant * ((t / 2)⁻¹ ^ 3 + (t / 2)⁻¹))

private theorem cap_pos (hD : 0 < D) {t : ℝ} (ht : 0 < t) : 0 < cap D t := by
  have := gridDecayConstant_pos
  unfold cap
  positivity

private theorem separated {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {b : Spacing} {w t : ℝ} (h : Mesh.Input ν) (hD : 0 < D) (ht : 0 < t)
    (hb : b.val ≤ t / 2) (hw : w ^ 2 ≤ D * (varianceUnit _ h.positive.twoPoint_nonneg b).val ^ 2)
    (v : Site) (hv : t ≤ b.val * (‖v‖ + 1)) :
    w ^ 2 * spinTwoPoint ν v ≤ cap D t := by
  have hs : t / 2 ≤ dist (position b 0) (position b v) := by
    rw [show dist (position b 0) (position b v) = b.val * dist 0 v from dist_sample_site b 0 v,
      dist_zero_left]
    linarith only [hb, hv]
  have hu := grid_spinTwoPoint h.reflected h.symmetric h.positive.twoPoint_nonneg b 0 v
    (half_pos ht) hs
  rw [sub_zero, ← cell_volume_mul_unit h.positive.twoPoint_nonneg, mul_pow, ← pow_mul,
    mul_assoc, mul_comm _ (b.val ^ 6)] at hu
  refine (mul_le_mul_of_nonneg_right hw (h.positive.twoPoint_nonneg v)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left hu (pow_pos b.property 6)) hD.le

/-- One neighborhood works for all sequences satisfying the same bound.
In particular, it remains valid after choosing a new physical zoom. -/
theorem uniform_near (hD : 0 < D) (hX : X ≠ 0) (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ {a : ℕ → Spacing} {ρ : ℕ → ProbabilityMeasure (SpinConfiguration 2)}
      {z : ℕ → Spacing → Spacing} {x : ℕ → Site},
      Vanishing a → BoxBound ρ a z D → Tendsto (fun i => position (a i) (x i)) atTop (𝓝 X) →
      ∀ᶠ i in atTop, ∀ y : Site, dist (position (a i) y) X ≤ δ →
        |(z i (a i)).val ^ 2 * spinTwoPoint (ρ i) y -
         (z i (a i)).val ^ 2 * spinTwoPoint (ρ i) (x i)| ≤ ε := by
  let t := ‖X‖ / 16
  have hX₀ := norm_pos_iff.mpr hX
  have ht : 0 < t := by unfold t; positivity
  have hC := cap_pos hD ht
  let δ := min (t / 8) (ε / (2 * (5 * cap D t / t)))
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  refine ⟨δ, hδ, ?_⟩
  intro a ρ z x ha hb hx
  filter_upwards [hb, Tendsto.eventually_le_const (half_pos ht) ha,
    (tendsto_iff_dist_tendsto_zero.mp hx).eventually_le_const hδ,
    hx.norm.eventually_const_le (show 8 * t < ‖X‖ by unfold t; linarith)]
    with i hi hi' hxi hn y hy
  obtain ⟨h, hw⟩ := hi
  have hr : Drop.Regular (ρ i) := ⟨h.reflected, h.symmetric, h.positive.twoPoint_nonneg⟩
  have hd : dist (position (a i) y) (position (a i) (x i)) ≤ 2 * δ :=
    (dist_triangle_right _ _ X).trans (by rw [two_mul]; exact add_le_add hy hxi)
  have hsize : δ ≤ t / 8 := min_le_left _ _
  have hsmall : δ * (2 * (5 * cap D t / t)) ≤ ε :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  exact (displacement hr (z i (a i)).property ht hC (separated h hD ht hi' hw)
    (show 4 * t + 10 * dist (position (a i) y) (position (a i) (x i)) ≤
      ‖position (a i) (x i)‖ by linarith only [hd, hsize, hn, ht])).trans
    ((mul_le_mul_of_nonneg_left hd (by positivity)).trans (by linarith only [hsmall]))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat
