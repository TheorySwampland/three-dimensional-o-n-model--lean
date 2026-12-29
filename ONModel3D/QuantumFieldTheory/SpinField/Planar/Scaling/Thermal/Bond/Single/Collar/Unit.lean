module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Collar.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Collar.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Outer.Near
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Template

/-! Approach the unit annulus from within by dilating a bounded probe.
The smaller annular projections are controlled by the unit projection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Collar

open Critical Critical.Interaction Filter MeasureTheory
open NonGaussian (betaChi)
open Collision (HasProducts)
open scoped InnerProductSpace Topology BoundedContinuousFunction

variable {ν : Bond.State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
    {u : ℕ → ℕ} {b Δ : ℝ} {F : Bond.Test}
variable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : f ≠ 0)
    (h : Uniqueness.Realizes ν S f u Q) (hs : Scales Q Δ)
include hν hS hf h hs

theorem unit (hF : ‖F‖ ≤ 1) (hA : Annular b F) (hb : b < 1/8) :
    Outer.predict (1/4) (probe Q F) = project 1 (probe Q F) := by
  let t : ℕ → Spacing := fun i => ⟨1+1/((i:ℝ)+1),show (0:ℝ) < _ by positivity⟩
  have ht (i : ℕ) : 1 < (t i).val := lt_add_of_pos_right _ (by positivity)
  have hl : Tendsto (fun i => (t i).val) atTop (𝓝 1) := by
    simpa only [add_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1
  have hc := Outer.at_probe hs (fun i => (ht i).le) hl F
  have hp := ((Outer.space Q (1/4)).starProjection.continuous.continuousAt.tendsto.comp hc).norm
  apply identifies
  refine le_of_tendsto (hp.pow 2) ?_
  filter_upwards [hl.eventually_lt_const (show (1:ℝ) < 4/3 by norm_num)] with i hi
  let s := reciprocalScale (t i)
  have hs' : s.val < 1 := inv_lt_one_of_one_lt₀ (ht i)
  have hs'' : 3/4 < s.val := by
    change 3/4 < (t i).val⁻¹
    rw [lt_inv_comm₀ (by norm_num) (t i).property]
    norm_num
    linarith only [hi]
  have hG : ‖resize Δ s F‖ ≤ 1 :=
    (BoundedContinuousFunction.norm_le zero_le_one).mpr fun ω =>
      (F.norm_coe_le_norm (field Δ s ω)).trans hF
  have hb' : s.val*b < 1/8 := by
    linarith only [hs',mul_lt_mul_of_pos_left hb s.property]
  have hu := unit_bound (r := s.val/4) hν hS hf h hG (resize_annular Δ s hA) hb'
    (by linarith only [hs'']) (by linarith only [hs'])
  rw [show 4*(s.val/4) = s.val by ring,← action_probe hs] at hu
  exact hu.trans (contract hs s F)

theorem equality (hA : Annular b F) (hb : b < 1/8) :
    Outer.predict (1/4) (probe Q F) = project 1 (probe Q F) := by
  let c := max 1 ‖F‖
  have hc : 0 < c := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hG : ‖c⁻¹ • F‖ ≤ 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hc),inv_mul_le_iff₀ hc,mul_one]
    exact le_max_right _ _
  have ha : Annular b (c⁻¹ • F) := fun ω η he => congrArg (c⁻¹ • ·) (hA ω η he)
  have he := unit hν hS hf h hs hG ha hb
  change (Outer.space Q (1/4)).starProjection (BoundedContinuousFunction.toLp 2 Q.toMeasure ℝ
    (c⁻¹ • F)) = (subspace Q 1).starProjection (BoundedContinuousFunction.toLp 2 Q.toMeasure ℝ
    (c⁻¹ • F)) at he
  rw [map_smul,map_smul,map_smul] at he
  exact smul_right_injective _ (inv_ne_zero hc.ne') he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Collar
end
