module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Flux.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Band.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Rim.Read
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform positive and negative exponential moments of the
centered perturbation. Apply the signed estimate to each half,
then use reflection invariance in the background law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Flux

open Critical Critical.Interaction Filter MeasureTheory Real Set NonGaussian
open Selection.Letter.Packet.Field.Plane (zeroMirror)
open Polar (doubled)
open Sphere (whole)
open Level.Near.Rim (Located)

variable {P Q : FieldLaw 2} {L A s T σ δ Δ : ℝ} {U : Lp ℝ 2 Q.toMeasure}
    {m : MomentFamily 2} {hm : RepresentsMoments Q m}
    {hz : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure}

theorem double_exp (hac : P.toMeasure ≪ Q.toMeasure)
    (hz : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure)
    (hz' : MeasurePreserving zeroMirror P.toMeasure P.toMeasure)
    (hi : Integrable (⇑U) P.toMeasure)
    (ht : Integrable (fun w => exp (2*L*shift P U w)) P.toMeasure)
    (hb : (∫ w, exp (2*L*shift P U w) ∂P.toMeasure) ≤ exp 1) :
    Integrable (fun w => exp (L*shift P (doubled hz U) w)) P.toMeasure ∧
    (∫ w, exp (L*shift P (doubled hz U) w) ∂P.toMeasure) ≤ exp 1 := by
  let f := fun w => exp (L*shift P U w)
  have hf : AEStronglyMeasurable f P.toMeasure :=
    continuous_exp.comp_aestronglyMeasurable
      ((hi.aestronglyMeasurable.sub aestronglyMeasurable_const).const_mul L)
  have he : (fun w => f w ^ 2) = (fun w => exp (2*L*shift P U w)) := by
    funext w
    rw [sq,two_mul,add_mul,exp_add]
  have he' : Integrable (fun w => f w^2) P.toMeasure := he.symm ▸ ht
  have he'' : (∫ w, f w^2 ∂P.toMeasure) ≤ exp 1 := by rw [he]; exact hb
  have hc : (∫ w, f (zeroMirror w)^2 ∂P.toMeasure) ≤ exp 1 := by
    have hm : AEStronglyMeasurable (fun w => f w^2) (P.toMeasure.map zeroMirror) := by
      rw [hz'.map_eq]
      exact he'.aestronglyMeasurable
    rw [← integral_map hz'.measurable.aemeasurable hm,hz'.map_eq]
    exact he''
  have hp := sqrt_pos_of_pos (exp_pos 1)
  have hm := integral_mul_le (f := f) (g := f ∘ zeroMirror) hp hp hf
    (hf.comp_measurePreserving hz') he' (hz'.integrable_comp_of_integrable he')
    (by rw [sq_sqrt (exp_pos _).le]; exact he'') (by rw [sq_sqrt (exp_pos _).le]; exact hc)
  have hg : (fun w => exp (L*shift P (doubled hz U) w)) =ᵐ[P.toMeasure]
      fun w => f w * (f ∘ zeroMirror) w := by
    filter_upwards [shift_double hac hz hz' hi] with w hw using by rw [hw,mul_add,exp_add]; rfl
  exact ⟨hm.1.congr hg.symm,(integral_congr_ae hg).trans_le
    (hm.2.trans_eq (Real.mul_self_sqrt (exp_pos _).le))⟩

theorem moment_of_half (hac : P.toMeasure ≪ Q.toMeasure)
    (hz : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure)
    (hz' : MeasurePreserving zeroMirror P.toMeasure P.toMeasure)
    (hi : Integrable (⇑U) P.toMeasure) (hl : 1 ≤ L)
    (hp : Response.Change P.toMeasure 1 (fun w => 8*L*U w))
    (hn : Response.Change P.toMeasure 1 (fun w => 8*L*(-U : Lp ℝ 2 Q.toMeasure) w)) :
    Interpolate.Moment P.toMeasure L (shift P (doubled hz U)) := by
  have hneg : Response.Change P.toMeasure 1 (fun w => 2*(-(4*L))*U w) := by
    refine hn.congr (hac.ae_le ?_)
    filter_upwards [Lp.coeFn_neg U] with w hw
    rw [hw,Pi.neg_apply]
    ring
  have hpos : Response.Change P.toMeasure 1 (fun w => 2*(4*L)*U w) := by
    rw [show 2*(4*L) = 8*L by ring]
    exact hp
  have h₁ := double_exp hac hz hz' hi hpos.exponential.1 hpos.exponential.2
  have h₂ := double_exp hac hz hz' hi hneg.exponential.1 hneg.exponential.2
  exact Interpolate.moment hl
    (((Lp.aestronglyMeasurable _).mono_ac hac).sub aestronglyMeasurable_const) h₁.1 h₂.1 h₁.2 h₂.2

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hd : Scales Q Δ)
    (hc : Stress.ConformalLaw (Rigid.normalizedLaw Q) Δ)

local notation "u₀" => And.left (And.right (Sphere.calibrate hν hS hp hQ hd))
local notation "c₀" => (√(Rigid.line Q 1))⁻¹

include hc in
theorem moment (hP : P.toMeasure = Q.toMeasure.tilted (fun w => T * whole u₀ w))
    (hz : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure)
    (hz' : MeasurePreserving zeroMirror P.toMeasure P.toMeasure)
    (hT : 0 ≤ T) (hA : 0 < A) (hL : 1 ≤ L) (hf : 8*L*A ≤ T)
    (h : Band.Estimate P hm c₀ Δ A s σ δ) (hk : (8*L)^2 * (2*(δ*π)^2) < 1)
    (hl : Located u₀ A s U) :
    Interpolate.Moment P.toMeasure L (shift P (doubled hz U)) := by
  have hΔ := prepare_dimension hν hS hp hQ hd
  have he := Sphere.calibrate hν hS hp hQ hd
  have hi := (Response.tilted_mean u₀ he.2.2 he.1 hz T U).1
  rw [← hP] at hi
  refine moment_of_half h.ac hz hz' hi hL ?_ ?_
  all_goals
    rw [hP]
    obtain ⟨F,G,X,Y,h₁,h₂,h₃,h₄,_,_,hx,hy,hU⟩ := hl
    have hX := (h.full hν hS hp hQ hΔ hA h₁ h₃ hx).2
    have hY := (h.full hν hS hp hQ hΔ hA h₂ h₄ hy).2
    have hp' : 0 ≤ 8*L := mul_nonneg (by norm_num) (zero_le_one.trans hL)
    have hb := add_le_add (pow_le_pow_left₀ (norm_nonneg _) hX 2)
      (pow_le_pow_left₀ (norm_nonneg _) hY 2)
    rw [← two_mul] at hb
    have hsmall := lt_of_le_of_lt (mul_le_mul_of_nonneg_left hb (sq_nonneg (8*L))) hk
    rw [hU]
  · exact Response.change_upper hz hν hS hp hQ hd hc hT hp' hf h₁ h₂ hx hy hsmall
  rw [neg_sub]
  rw [add_comm (‖X‖^2)] at hsmall
  exact Response.change_upper hz hν hS hp hQ hd hc hT hp' hf h₂ h₁ hy hx hsmall

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Flux
end
