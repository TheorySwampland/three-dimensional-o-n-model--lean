module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Heat.Tame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Ward.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The derivative of the reflected overlap only uses the
linearized field change, evaluated in the tilted law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Heat

open Critical Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point)
open scoped Topology
open Selection.Letter.Packet.Field.Annulus renaming move → shiftField
open Selection.Letter.Packet.Field.Annulus (move_zero)
open Selection.Letter.Packet.Field.Plane (zeroMirror)
open MirrorCap.Shift (tick tick_zero errorBound control square remainder)
open Polar (doubled doubled_ae)
open Ward (atField ratio)

variable {Q : FieldLaw 2} {s σ ρ D : ℝ} {X : Lp ℝ 2 Q.toMeasure}

def translate (X : Lp ℝ 2 Q.toMeasure) (s : ℝ) (w : Field 2) := X (shiftField (tick s) w)

def weightPair (X : Lp ℝ 2 Q.toMeasure) (s : ℝ) (w : Field 2) :=
  translate X s w + X (zeroMirror w)

def overlapPair (X : Lp ℝ 2 Q.toMeasure) (s : ℝ) :=
  ∫ w, exp (weightPair X s w) ∂Q.toMeasure

def difference (X : Lp ℝ 2 Q.toMeasure)
    (hv : ∀ s, MeasurePreserving (shiftField (tick s)) Q.toMeasure Q.toMeasure) (s : ℝ) :=
  Lp.compMeasurePreserving _ (hv s) X - X

theorem difference_ae (X : Lp ℝ 2 Q.toMeasure)
    (hv : ∀ s, MeasurePreserving (shiftField (tick s)) Q.toMeasure Q.toMeasure) (s : ℝ) :
    ⇑(difference X hv s) =ᵐ[Q.toMeasure] fun w => translate X s w - X w := by
  filter_upwards [Lp.coeFn_sub (Lp.compMeasurePreserving _ (hv s) X) X,
    Lp.coeFn_compMeasurePreserving X (hv s)] with w hw hh
  exact hw.trans (congrArg (· - X w) hh)

theorem translate_zero (X : Lp ℝ 2 Q.toMeasure) (w : Field 2) : translate X 0 w = X w := by
  rw [translate,tick_zero,move_zero]

theorem difference_zero (X : Lp ℝ 2 Q.toMeasure)
    (hv : ∀ s, MeasurePreserving (shiftField (tick s)) Q.toMeasure Q.toMeasure) :
    difference X hv 0 = 0 := by
  apply Lp.ext
  filter_upwards [difference_ae X hv 0,Lp.coeFn_zero ℝ 2 Q.toMeasure] with w hw hh
  rw [hw,translate_zero,sub_self,hh]
  rfl

theorem wave_bound (hσ : 0 < σ) (hρ : 0 < ρ) (hs : 0 < s)
    (h : Tame Q.toMeasure rate σ X)
    (hv : MeasurePreserving (shiftField (tick s)) Q.toMeasure Q.toMeasure)
    (hd : Tame Q.toMeasure rate (ρ*s) (fun w => translate X s w - X w)) :
    (∫ w, (exp (translate X s w) - exp (X w))^2 ∂Q.toMeasure) ≤ errorBound σ ρ 1 2 * s^2 := by
  have k : Tame Q.toMeasure rate σ (translate X s) := h.comp hv
  have he := MirrorCap.Shift.control k h hd hσ hρ hs 1 2
    (fun w => (exp (translate X s w) - exp (X w))^2)
    (((continuous_exp.comp_aestronglyMeasurable k.measurable).sub
      (continuous_exp.comp_aestronglyMeasurable h.measurable)).pow 2)
    (fun w => (abs_of_nonneg (sq_nonneg _)).trans_le (by
      simpa only [one_mul,mul_one] using MirrorCap.Shift.square 1 (translate X s w) (X w)))
  exact (le_abs_self _).trans he.2

variable (hz : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure)
    (hv : ∀ s, MeasurePreserving (shiftField (tick s)) Q.toMeasure Q.toMeasure)

theorem paired (X : Lp ℝ 2 Q.toMeasure) :
    ⇑(doubled hz X) =ᵐ[Q.toMeasure] weightPair X 0 := by
  refine (doubled_ae hz X).trans (.of_forall fun w => ?_)
  rw [weightPair,translate_zero]

theorem linear (hσ : 0 < σ) (hρ : 0 < ρ) (hs : 0 < s) (h : Tame Q.toMeasure rate σ X)
    (hd : Tame Q.toMeasure rate (ρ*s) (fun w => translate X s w - X w)) :
    |overlapPair X s - overlapPair X 0 -
      overlapPair X 0 * atField (doubled hz X) (difference X hv s)| ≤
        errorBound (2*σ) ρ 1 1 * s^2 := by
  have hx : Tame Q.toMeasure rate (2*σ) (weightPair X s) :=
    Tame.add rate_pos (h.comp (hv s)) (h.comp hz)
  have hy : Tame Q.toMeasure rate (2*σ) (weightPair X 0) :=
    Tame.add rate_pos (h.comp (hv 0)) (h.comp hz)
  have he (w) : weightPair X s w - weightPair X 0 w = translate X s w - X w := by
    rw [weightPair,weightPair,translate_zero,add_sub_add_right_eq_sub]
  have hp := mul_pos two_pos hσ
  have h₁ := continuous_exp.comp_aestronglyMeasurable hx.measurable
  have h₂ := continuous_exp.comp_aestronglyMeasurable hy.measurable
  have hh := (MirrorCap.Shift.control hx hy (hd.congr (.of_forall fun w => (he w).symm)) hp hρ hs 1 1
    (fun w => exp (weightPair X s w) - exp (weightPair X 0 w) -
      (translate X s w-X w) * exp (weightPair X 0 w))
    ((h₁.sub h₂).sub (hd.measurable.mul h₂)) (fun w => by
      simpa only [he,one_mul] using MirrorCap.Shift.remainder 1 (weightPair X s w) (weightPair X 0 w))).2
  have hi := hx.exp_mem rate_pos hp
  have hj := hy.exp_mem rate_pos hp
  have hk := ((Lp.memLp (difference X hv s)).ae_eq (difference_ae X hv s)).integrable_mul hj
  have h₃ := hj.integrable one_le_two
  erw [integral_sub ((hi.integrable one_le_two).sub h₃) hk,integral_sub (hi.integrable one_le_two) h₃] at hh
  have h₄ : 0 < overlapPair X 0 := integral_exp_pos h₃
  have h₅ : (∫ w, exp (doubled hz X w) ∂Q.toMeasure) = overlapPair X 0 :=
    integral_congr_ae ((paired hz X).fun_comp exp)
  have h₆ : (∫ w, difference X hv s w * exp (doubled hz X w) ∂Q.toMeasure) =
      ∫ w, (translate X s w-X w) * exp (weightPair X 0 w) ∂Q.toMeasure :=
    integral_congr_ae ((difference_ae X hv s).mul ((paired hz X).fun_comp exp))
  rw [ratio,h₅,h₆,← mul_div_assoc,mul_div_cancel_left₀ _ h₄.ne']
  exact hh

theorem derivative (hσ : 0 < σ) (hρ : 0 < ρ) (h : Tame Q.toMeasure rate σ X)
    (hd : ∀ s ∈ Ioc (0:ℝ) 1, Tame Q.toMeasure rate (ρ*s) (fun w => translate X s w - X w))
    (hd₁ : HasDerivWithinAt (fun s => atField (doubled hz X) (difference X hv s)) D (Ici 0) 0) :
    HasDerivWithinAt (overlapPair X) (overlapPair X 0 * D) (Ici 0) 0 := by
  let C := errorBound (2*σ) ρ 1 1
  let f := overlapPair X
  let g := fun s => overlapPair X 0 * atField (doubled hz X) (difference X hv s)
  have hg := hd₁.const_mul (overlapPair X 0)
  have h₀ : g 0 = 0 := by
    unfold g
    rw [difference_zero,ratio]
    have he : (∫ w, (0 : Lp ℝ 2 Q.toMeasure) w * exp (doubled hz X w) ∂Q.toMeasure) = 0 := by
      refine (integral_congr_ae ?_).trans (integral_zero _ _)
      filter_upwards [Lp.coeFn_zero ℝ 2 Q.toMeasure] with w hw
      rw [hw,Pi.zero_apply,zero_mul]
    rw [he,zero_div,mul_zero]
  have ht : Tendsto (fun s => C*s) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [mul_zero] using (show Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) from
      tendsto_id.mono_left nhdsWithin_le_nhds).const_mul C
  have he : Tendsto (fun s => slope f 0 s - slope g 0 s) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ ht)
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with s hs
    rw [slope_def_field,slope_def_field,h₀,sub_zero,sub_zero,← sub_div,Real.norm_eq_abs,abs_div,
      abs_of_pos hs.1,div_le_iff₀ hs.1,mul_assoc,← sq]
    exact linear hz hv hσ hρ hs.1 h (hd s hs)
  apply HasDerivWithinAt.Ici_of_Ioi
  rw [hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi]
  have hg' : HasDerivWithinAt g (overlapPair X 0 * D) (Ioi 0) 0 := hg.mono Ioi_subset_Ici_self
  have hk := he.add ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp hg')
  simpa only [sub_add_cancel,zero_add] using hk

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Heat
end
