module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Normalize.Radial.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Tangent.Block.Fit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Integrate the radial divided difference on the magnetic
probability space itself. Only the three integrability hypotheses
on the reference signals are required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Response

namespace Rule

open Critical MeasureTheory Filter Reference
open Recovery.Letter Recovery.Layer.Match
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open scoped Classical

open Normalize (Slot)
open UniqueCFT.Report (Law)
open Draw (Stable variation)

open Normalize (table energy power)
open Normalize.Radial (price rate)

variable {μ : FieldLaw 2} {I J A : Type} [Fintype I] [Fintype J] [Fintype A]
    {T : (I → ℝ) → Law A} {K t lo D : ℝ}
    {X Y Z : Field 2 → Slot I J → ℝ}

theorem mean (hp : Integrable (fun ω => power (Z ω)) μ.toMeasure)
    (hp' : (∫ ω, power (Z ω) ∂μ.toMeasure) ≤ D)
    (hq : Integrable (fun ω => (energy (Z ω)-1)^2) μ.toMeasure)
    (hq' : (∫ ω, (energy (Z ω)-1)^2 ∂μ.toMeasure) ≤ (t^2)^2)
    (hu : Block.Bound μ (fun ω => Y ω - Z ω) ((t^2)^2)) (K lo : ℝ) :
    Integrable (fun ω => price K t lo (Z ω) (Y ω)) μ.toMeasure ∧
    (∫ ω, price K t lo (Z ω) (Y ω) ∂μ.toMeasure) ≤ K^2 * rate t lo D ((t^2)^2) ((t^2)^2) := by
  have h : Integrable (fun ω => 2*power (Z ω) + 2*‖Y ω-Z ω‖^2) μ.toMeasure :=
    (hp.const_mul _).add (hu.1.const_mul _)
  have h' : Integrable (fun ω => 16*((energy (Z ω)-1)^2 + ‖Y ω-Z ω‖^2)) μ.toMeasure :=
    (hq.add hu.1).const_mul _
  refine ⟨((h.const_mul _).add (h'.const_mul _)).const_mul _,?_⟩
  unfold Normalize.Radial.price Normalize.Radial.rate
  rw [integral_const_mul,integral_add (h.const_mul _) (h'.const_mul _),
    integral_const_mul,integral_const_mul,integral_add (hp.const_mul _) (hu.1.const_mul _),
    integral_const_mul,integral_const_mul,integral_const_mul,integral_add hq hu.1]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg K)
  exact add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left hp' zero_le_two) (mul_le_mul_of_nonneg_left hu.2 zero_le_two))
      (sq_nonneg _))
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (add_le_add hq' hu.2) (by norm_num : (0:ℝ) ≤ 16)) (sq_nonneg _))

theorem point (hs : Stable T K) {L a b : ℝ} (hs' : Stable (table J t T) L)
    (hl : 0 < lo) (ht : 0 < t) (ha : lo ≤ a) (hb : lo ≤ b)
    (x y z : Slot I J → ℝ) :
    variation (table J t T x) (table J t T y)^2 ≤
      2*L^2 * ‖x - (a/b) • y‖^2 + 2 * (price K t lo z (b⁻¹ • y) * (a-b)^2) := by
  let U := table J t T
  have h := Normalize.Radial.point hs hl ha hb ht z (b⁻¹ • y)
  rw [smul_smul,← div_eq_mul_inv,smul_inv_smul₀ (hl.trans_le hb).ne'] at h
  refine le_trans ?_ (add_le_add_right (mul_le_mul_of_nonneg_left h zero_le_two) _)
  have hh := hs'.bound x ((a/b) • y)
  rw [norm_sub_rev] at hh
  have hu := (Draw.variation_triangle (U x) (U ((a/b) • y)) (U y)).trans (add_le_add hh le_rfl)
  have hn : 0 ≤ variation (U x) (U y) := Finset.sum_nonneg fun _ _ => abs_nonneg _
  change variation (U x) (U y)^2 ≤ 2*L^2 * ‖x - (a/b) • y‖^2 +
    2 * variation (U ((a/b) • y)) (U y)^2
  linarith only [pow_le_pow_left₀ hn hu 2,
    sq_nonneg (L*‖x-(a/b) • y‖ - variation (U ((a/b) • y)) (U y))]

end Rule

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Response
end
