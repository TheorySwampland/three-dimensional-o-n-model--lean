module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Entry
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn

/-! The moving aperture is a global homeomorphism for a common
interval of physical times. The interval depends on the chosen
physical radius and is independent of the stress word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Parallel

open Filter QFTInfra.Foundation QFTInfra.CFT
open scoped Topology ContDiff NNReal
open Delete.Exterior.Shell (base base_smooth Control control axis_le)

variable {o : Point 2} {r t : ℝ}

structure Deformation (r t : ℝ) : Prop where
  positive : 0 < r
  small : |t| ≤ r
  close : ∃ A : ℝ, Control (Point 2) A ∧ |t| * A ≤ r/2
  slope : ∀ y, 0 < 1 + t * component r⁻¹ ∅ y 2

theorem deformation (hr : 0 < r) : ∀ᶠ u : ℝ in 𝓝 0, Deformation r u := by
  obtain ⟨A,hA⟩ := control (Point 2)
  obtain ⟨B,_,hB⟩ := cost r⁻¹
  have hv := (continuous_abs.tendsto (0:ℝ))
  filter_upwards [hv.eventually_le_const (by simpa using hr),
    (hv.mul_const A).eventually_le_const (show |(0:ℝ)| * A < r/2 by simp [hr]),
    (hv.mul_const B).eventually_lt_const (by simp : |(0:ℝ)| * B < 1)] with u hu ha hb
  refine ⟨hr,hu,⟨A,hA,ha⟩,fun y => ?_⟩
  have h : |u*component r⁻¹ ∅ y 2| < 1 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (hB ..) (abs_nonneg u)).trans_lt hb
  linarith only [(abs_lt.mp h).1]

theorem Deformation.regular {ι : Type*} {Z : Experiment ι} (h : Deformation Z.unit t) :
    Z.RegularTime t := by
  obtain ⟨_,hA,hB⟩ := h.close
  exact ⟨h.small,stable hA h.positive hB _⟩

def slide (r t : ℝ) (y : Point 2) := y + ((t/r) * (1-base y)) • axis (d := 2) 2

theorem Deformation.approx (h : Deformation r t) (y z : Point 2) :
    ‖slide r t y - slide r t z - (y-z)‖ ≤ 1/2 * ‖y-z‖ := by
  obtain ⟨A,hA,ht⟩ := h.close
  have hr := h.positive
  have he : |t/r| * A ≤ 1/2 := by
    rw [abs_div,abs_of_pos hr,div_mul_eq_mul_div,div_le_iff₀ hr]
    linarith only [ht]
  rw [slide,slide,add_sub_add_comm,add_sub_cancel_left,← sub_smul,
    ← mul_sub,sub_sub_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_mul]
  refine (mul_le_of_le_one_right (by positivity) (axis_le _)).trans ?_
  refine (mul_le_mul_of_nonneg_left (hA.base z y) (abs_nonneg _)).trans ?_
  rw [← mul_assoc,dist_comm,dist_eq_norm]
  exact mul_le_mul_of_nonneg_right he (norm_nonneg _)

theorem Deformation.homeo (h : Deformation r t) (o : Point 2) :
    ∃ F : Point 2 ≃ₜ Point 2, ⇑F = travel o r t := by
  let c : ℝ≥0 := ⟨1/2,by norm_num⟩
  let e := ContinuousLinearEquiv.refl ℝ (Point 2)
  have he : ApproximatesLinearOn (slide r t) (e : Point 2 →L[ℝ] Point 2) Set.univ c :=
    fun x _ y _ => h.approx x y
  have hc : c < ‖(e.symm : Point 2 →L[ℝ] Point 2)‖₊⁻¹ := by
    change c < ‖ContinuousLinearMap.id ℝ (Point 2)‖₊⁻¹
    rw [ContinuousLinearMap.nnNorm_id,inv_one,← NNReal.coe_lt_coe]
    change (1:ℝ)/2 < 1
    norm_num
  let f := he.toHomeomorph _ (.inr hc)
  refine ⟨(f.trans (Homeomorph.smulOfNeZero r h.positive.ne')).trans
    (Homeomorph.addLeft o),?_⟩
  funext y
  change o + r • slide r t y = _
  rw [slide,smul_add,smul_smul,← mul_assoc,mul_div_cancel₀ _ h.positive.ne',
    travel,add_assoc]

theorem travel_smooth (o : Point 2) (r t : ℝ) : ContDiff ℝ ∞ (travel o r t) := by
  exact (contDiff_const.add (contDiff_id.const_smul r)).add
    ((contDiff_const.mul (contDiff_const.sub base_smooth)).smul contDiff_const)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Parallel
end
