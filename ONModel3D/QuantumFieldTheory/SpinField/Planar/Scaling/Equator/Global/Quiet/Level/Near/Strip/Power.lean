module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A power weight with independent orders at zero and infinity.
Multiplying the argument by an inverse length gives the local
part of the one-dimensional kernel estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Strip

open MeasureTheory Set Real Filter

variable {r s e : ℝ}

/-- The order near zero is r, the order at infinity is r+s. -/
def profile (r s x : ℝ) := |x|^(-r) * (max 1 |x|)^(-s)

theorem profile_nonneg (r s x : ℝ) : 0 ≤ profile r s x := by unfold profile; positivity

@[fun_prop]
theorem measurable_profile (r s : ℝ) : Measurable (profile r s) := by
  unfold profile
  fun_prop

theorem integrable_profile (hr : r < 1) (hs : 1 < r+s) : Integrable (profile r s) := by
  have h₁ : IntegrableOn (profile r s) (Ioc 0 1) := by
    have hh : IntegrableOn (fun x : ℝ => x ^ (-r)) (Ioc 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith only [hr]))
    refine hh.congr_fun (fun x hx => ?_) measurableSet_Ioc
    rw [profile,abs_of_pos hx.1,max_eq_left hx.2,one_rpow,mul_one]
  have h₂ : IntegrableOn (profile r s) (Ioi 1) := by
    refine (integrableOn_Ioi_rpow_of_lt (show -r + -s < -1 by linarith only [hs])
      zero_lt_one).congr_fun (fun x hx => ?_) measurableSet_Ioi
    have hx' : 0 < x := zero_lt_one.trans hx
    change x ^ (-r + -s) = _
    rw [profile,abs_of_pos hx',max_eq_right (le_of_lt hx),rpow_add hx']
  have h : IntegrableOn (profile r s) (Ici 0) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi,← Ioc_union_Ioi_eq_Ioi zero_le_one]
    exact h₁.union h₂
  have h' : IntegrableOn (profile r s) (Iic 0) := by
    have hh := (MeasurePreserving.integrableOn_comp_preimage (Measure.measurePreserving_neg _)
      (Homeomorph.neg ℝ).measurableEmbedding).2 h
    simpa [Function.comp_def,profile] using! hh
  rw [← integrableOn_univ,← Iic_union_Ici (a := (0 : ℝ))]
  exact h'.union h

theorem profile_first (hr : r+e/2 < 1) (hs : 1 < r+e/2+s) :
    Integrable (fun x => profile r s x * |x|^(-(e/2))) := by
  refine (integrable_profile hr hs).congr ?_
  filter_upwards [Measure.ae_ne volume (0:ℝ)] with x hx
  rw [profile,profile,neg_add,rpow_add (abs_pos.mpr hx)]
  ring

theorem profile_second (hr : r+e/2 < 1) (hs : 1 < r+e/2+s) :
    Integrable (fun x => profile r s x ^ 2 * |x|^(-e) * |x|) := by
  refine (integrable_profile (r := 2*r+e-1) (s := 2*s)
    (by linarith only [hr]) (by linarith only [hs])).congr ?_
  filter_upwards [Measure.ae_ne volume (0:ℝ)] with x hx
  have hx' := abs_pos.mpr hx
  have hp : 0 < max 1 |x| := zero_lt_one.trans_le (le_max_left _ _)
  rw [profile,profile,show -(2*r+e-1) = -r + -r + -e + 1 by ring,
    show -(2*s) = -s + -s by ring,rpow_add hx',rpow_add hx',rpow_add hx',
    rpow_add hp,rpow_one]
  ring

def localKernel (e r s : ℝ) (x y : ℝ) :=
  (profile r s x ^ 2 * |x|^(-e)) * profile e 1 ((x-y)/x)

theorem local_nonneg (e r s x y : ℝ) : 0 ≤ localKernel e r s x y :=
  mul_nonneg (by positivity) (profile_nonneg ..)

theorem local_integrable (he : e ∈ Ioo (0:ℝ) 1) (hr : r+e/2 < 1) (hs : 1 < r+e/2+s) :
    Integrable (fun z : ℝ × ℝ => localKernel e r s z.1 z.2) := by
  have hi := integrable_profile he.2 (s := 1) (by linarith only [he.1])
  rw [Measure.volume_eq_prod]
  refine (integrable_prod_iff (Measurable.aestronglyMeasurable (by unfold localKernel profile; fun_prop))).mpr ⟨?_,?_⟩
  · filter_upwards [Measure.ae_ne volume (0:ℝ)] with x hx
    exact ((hi.comp_div hx).comp_sub_left x).const_mul _
  refine ((profile_second hr hs).mul_const (∫ t, profile e 1 t)).congr ?_
  filter_upwards [Measure.ae_ne volume (0:ℝ)] with x hx
  simp only [norm_of_nonneg (local_nonneg _ _ _ _ _)]
  unfold localKernel
  rw [integral_const_mul,integral_sub_left_eq_self (fun t => profile e 1 (t/x)),
    Measure.integral_comp_div,smul_eq_mul]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Strip
end
