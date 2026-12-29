module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Conditional
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Overlap.Total.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Each movement of a conditional error pays at most twice its absolute
value. The common law and conditional contraction bound the sum in every
positive integral moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus

open Reference MeasureTheory Meet.Reading
open Finset
open scoped Classical

open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Meet Stress Critical Recovery.Smooth.Exterior StatisticalMechanics
open Planar.Recovery.Strong.Magnetic (info)

open Recovery.Layer.Match.Stair (point)
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)
open QFTInfra.Foundation
open scoped ENNReal


variable {A : Type} [Fintype A] {μ : FieldLaw 2} {Δ : ℝ}
    {X Y : Field 2 → ℝ} {r R : Spacing} {n : ℕ}

theorem point_half (i : ↥(box n)) : ‖point n i.val‖ ≤ 1/2 := by
  rw [Recovery.Layer.Match.Stair.norm_point,div_le_iff₀ (Nat.cast_pos.mpr (width_pos _))]
  refine (mem_box_norm.mp i.property).trans ?_
  unfold width
  push_cast
  linarith

theorem shift_cost (hμ : ConformalLaw μ Δ) (hX : Local r X) (hy : Prediction μ R X Y)
    (V : ↥(box n) → Field 2 → A → ℝ)
    (hv : ∀ i ω, Variation (V i) ω ≤ 2 *
      |X (move (point n i.val) ω) - Y (move (point n i.val) ω)|)
    (p : ℕ) (hp : 0 < p) : lpNorm (Variation (∑ i, V i)) p μ.toMeasure ≤
      4*(width n:ℝ)^3 * lpNorm X p μ.toMeasure := by
  let D := |X - Y|
  have hD : MemLp D p μ.toMeasure := ((hX.mem μ p).sub (hy.local.mem μ p)).abs
  have hg : ∀ ω, ‖Variation (∑ i, V i) ω‖ ≤ ((2:ℝ) • tiled n D) ω := by
    intro ω
    rw [Real.norm_of_nonneg (variation_nonneg ..),Pi.smul_apply,smul_eq_mul,tiled,
      Finset.mul_sum]
    exact (variation_sum V ω).trans (sum_le_sum fun i _ => hv i ω)
  refine (lpNorm_mono_real ((tiled_mem hμ n hD).const_smul (2:ℝ)) hg).trans ?_
  rw [lpNorm_const_smul]
  have he : lpNorm D p μ.toMeasure ≤ lpNorm X p μ.toMeasure + lpNorm X p μ.toMeasure := by
    unfold D
    rw [lpNorm_abs ((hX.mem μ p).sub (hy.local.mem μ p)).aestronglyMeasurable]
    exact (lpNorm_sub_le (hX.mem μ p) (by exact_mod_cast hp)).trans
      (add_le_add le_rfl (hy.bound hX hp))
  refine (mul_le_mul_of_nonneg_left ((tiled_bound hμ n hD hp).trans
    (mul_le_mul_of_nonneg_left he (by positivity))) (norm_nonneg (2:ℝ))).trans_eq ?_
  rw [Real.norm_of_nonneg two_pos.le]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus
end
