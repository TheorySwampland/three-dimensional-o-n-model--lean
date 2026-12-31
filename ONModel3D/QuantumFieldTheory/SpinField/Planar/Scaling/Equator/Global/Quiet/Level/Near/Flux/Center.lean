module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Ward.Order
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Interpolate.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Tilt.Center
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Center a magnetic reading under the actual spherical law.
Tilting a second time gives the physical expectation at the
new source, including the original centering constant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Flux

open Critical MeasureTheory Real Set Filter
open Level.Near.Ward (atField Positive)
open Selection.Letter.Packet.Field.Plane (zeroMirror)
open Polar (doubled doubled_ae)

variable {P Q : FieldLaw 2} {X Y Z : Field 2 → ℝ} {σ : ℝ}

def shift (P : FieldLaw 2) (X : Field 2 → ℝ) (w : Field 2) :=
  X w - ∫ w, X w ∂P.toMeasure

theorem centered (hi : Integrable X P.toMeasure) :
    (∫ w, shift P X w ∂P.toMeasure) = 0 := by
  unfold shift
  rw [integral_sub hi (integrable_const _),integral_const,probReal_univ,one_smul,sub_self]

theorem shift_add (hx : Integrable X P.toMeasure) (hy : Integrable Y P.toMeasure)
    (he : Z =ᵐ[P.toMeasure] X+Y) :
    shift P Z =ᵐ[P.toMeasure] shift P X + shift P Y := by
  filter_upwards [he] with w hw
  rw [Pi.add_apply,shift,shift,shift,hw,Pi.add_apply,integral_congr_ae he,integral_add' hx hy]
  ring

theorem shift_neg (he : Y =ᵐ[P.toMeasure] -X) :
    shift P Y =ᵐ[P.toMeasure] -shift P X := by
  filter_upwards [he] with w hw
  rw [Pi.neg_apply,shift,shift,hw,Pi.neg_apply,integral_congr_ae he]
  simp only [Pi.neg_apply,integral_neg]
  ring

theorem shift_double (hac : P.toMeasure ≪ Q.toMeasure)
    (hz : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure)
    (hz' : MeasurePreserving zeroMirror P.toMeasure P.toMeasure)
    {U : Lp ℝ 2 Q.toMeasure} (hi : Integrable (⇑U) P.toMeasure) :
    shift P (doubled hz U) =ᵐ[P.toMeasure]
      fun w => shift P U w + shift P U (zeroMirror w) := by
  have he : ⇑(doubled hz U) =ᵐ[P.toMeasure] ⇑U + (⇑U ∘ zeroMirror) :=
    hac.ae_le (doubled_ae hz U)
  have hv : (∫ w, (⇑U ∘ zeroMirror) w ∂P.toMeasure) = ∫ w, U w ∂P.toMeasure := by
    have hm : AEStronglyMeasurable (⇑U) (P.toMeasure.map zeroMirror) := by
      rw [hz'.map_eq]
      exact hi.aestronglyMeasurable
    rw [Function.comp_def,← integral_map hz'.measurable.aemeasurable hm,hz'.map_eq]
  exact (shift_add hi (hz'.integrable_comp_of_integrable hi) he).trans (.of_forall fun w => by
    simp only [Pi.add_apply,shift,hv]
    rfl)

def unit := √(2/rate)

theorem unit_pos : 0 < unit := sqrt_pos_of_pos (div_pos zero_lt_two rate_pos)

theorem square (hσ : 0 < σ) (h : Tame P.toMeasure rate σ X) :
    Integrable (fun w => X w^2) P.toMeasure ∧
    (∫ w, X w^2 ∂P.toMeasure) ≤ (unit * σ)^2 := by
  have hp := rate_pos
  have hi := (memLp_two_iff_integrable_sq h.measurable).mp (Tilt.square hσ h)
  refine ⟨hi,?_⟩
  have hb (w) : X w ^ 2 ≤ σ^2/rate * exp (rate*(X w/σ)^2) := by
    have hh : rate*(X w/σ)^2 ≤ exp (rate*(X w/σ)^2) := by
      linarith only [add_one_le_exp (rate*(X w/σ)^2)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ σ^2/rate))
    exact le_of_eq (by field_simp)
  refine (integral_mono hi (h.integrable.const_mul _) hb).trans ?_
  rw [integral_const_mul,unit,mul_pow,sq_sqrt (by positivity)]
  exact (mul_le_mul_of_nonneg_left h.bound (by positivity : 0 ≤ σ^2/rate)).trans_eq (by ring)

theorem mean_le (hσ : 0 < σ) (h : Tame P.toMeasure rate σ X) :
    (∫ w, X w ∂P.toMeasure) ≤ unit * σ := by
  obtain ⟨hi,hb⟩ := square hσ h
  have he := integral_mul_le (f := X) (g := fun _ => 1) (mul_pos unit_pos hσ) one_pos
    h.measurable aestronglyMeasurable_const hi (integrable_const _) hb (by simp)
  simpa only [mul_one] using he.2

theorem mixed (hσ : 0 < σ) (h : Tame P.toMeasure rate σ Y)
    {L : ℝ} (hx : Interpolate.Moment P.toMeasure L X) :
    Interpolate.mixed P.toMeasure X (shift P Y) L (unit*σ) := by
  have hi := (Tilt.square hσ h).integrable (by norm_num)
  let m := ∫ w, Y w ∂P.toMeasure
  obtain ⟨hj,hb⟩ := square hσ h
  have he : (fun w => shift P Y w^2) = fun w => Y w^2 - 2*m*Y w + m^2 := by
    funext w
    unfold shift m
    ring
  have hk : Integrable (fun w => Y w^2 - 2*m*Y w) P.toMeasure := hj.sub (hi.const_mul _)
  refine hx.mixed (mul_pos unit_pos hσ) (h.measurable.sub aestronglyMeasurable_const)
    (by rw [he]; exact hk.add (integrable_const _)) ?_
  rw [he,integral_add hk (integrable_const _),integral_sub hj (hi.const_mul _),integral_const_mul,
    integral_const,probReal_univ,one_smul]
  change (∫ w, Y w^2 ∂P.toMeasure) - 2*m*m + m^2 ≤ _
  linarith only [hb,sq_nonneg m]

variable {Δ c t : ℝ} {U V W : Lp ℝ 2 Q.toMeasure}
    {hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ}
    (hr : FirstZero.RegularLaw (Q.map fun w => c • w))

include hr in
theorem response (hP : P.toMeasure = Q.toMeasure.tilted U)
    (hU : Positive hu U) (hV : Positive hu (U+t • V)) (W : Lp ℝ 2 Q.toMeasure) :
    Interpolate.response P.toMeasure (shift P V) (shift P W) t =
      atField (U+t • V) W - atField U W := by
  obtain ⟨A,hA,ha⟩ := hU.tame hr
  obtain ⟨B,hB,hb⟩ := hV.tame hr
  let m := ∫ w, V w ∂P.toMeasure
  let g := fun w => t * V w
  have he : P.toMeasure.tilted (fun w => t * shift P V w) = P.toMeasure.tilted g := by
    have hc : Integrable (fun _ : Field 2 => exp (-(t*m))) P.toMeasure := integrable_const _
    have hh := tilted_tilted (f := fun _ => -(t*m)) hc g
    rw [tilted_const] at hh
    rw [hh]
    refine tilted_congr (.of_forall fun w => ?_)
    change t * (V w-m) = -(t*m)+t*V w
    ring
  have hv : P.toMeasure.tilted g = Q.toMeasure.tilted (⇑(U+t • V : Lp ℝ 2 Q.toMeasure)) := by
    rw [hP,tilted_tilted ((ha.exp_mem rate_pos hA).integrable (by norm_num))]
    refine tilted_congr ?_
    filter_upwards [Lp.coeFn_add U (t • V),Lp.coeFn_smul t V] with w hw hw'
    rw [hw,Pi.add_apply,Pi.add_apply,hw',Pi.smul_apply,smul_eq_mul]
  let := isProbabilityMeasure_tilted ((hb.exp_mem rate_pos hB).integrable (by norm_num))
  rw [Interpolate.response,he,hv]
  unfold shift
  rw [integral_sub (hV.integrable hr W) (integrable_const _),integral_const,probReal_univ,
    one_smul,hP]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Flux
end
