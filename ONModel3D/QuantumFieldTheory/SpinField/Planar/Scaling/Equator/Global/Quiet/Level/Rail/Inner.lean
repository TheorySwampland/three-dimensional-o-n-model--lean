module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Rail.Outer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Bridge.Deep
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The interior price is independent of the latitude. Integrating
that coordinate costs at most one, and the inverse curvature map
has Lipschitz constant one on the remaining interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Rail

open Set Real MeasureTheory Biarc Filter Bridge
open Loop (patch)
open Refined.Latitude (belt widths)
open Tip (Allow bend angleOf)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal NNReal

theorem bend_law (F : ℝ → ℝ≥0∞) :
    (∫⁻ s in widths, F (bend s)) ≤ ∫⁻ r in Icc (-3:ℝ) (-(3/2)), F r := by
  have hl : LipschitzWith 1 angleOf := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using Tip.angle_lip a b
  have hi : widths ⊆ angleOf '' Icc (-3:ℝ) (-(3/2)) := by
    intro s hs
    exact ⟨bend s,Tip.right_bend hs,Tip.angle_bend
      ⟨by linarith only [hs.1],by linarith only [hs.2,pi_gt_three]⟩⟩
  have hh := Tip.length_cover measurableSet_Icc hl.lipschitzOnWith hi
  rw [ENNReal.coe_one,one_smul] at hh
  let g := fun s => F (bend s)
  refine ((lintegral_mono' hh (le_refl g)).trans (lintegral_map_le g
    hl.continuous.measurable.aemeasurable)).trans_eq ?_
  simp only [g,Tip.bend_angle]

theorem bend_measurable : Measurable bend :=
  Real.continuous_cos.measurable.neg.div Real.continuous_sin.measurable

theorem bend_average (F : ℝ → ℝ≥0∞) (hm : Measurable F) :
    (∫⁻ z in patch, F (bend z.2)) ≤ ∫⁻ r in Icc (-3:ℝ) (-(3/2)), F r := by
  have hp : volume.restrict patch =
      (volume.restrict belt).prod (volume.restrict widths) := by
    rw [Measure.volume_eq_prod,Measure.prod_restrict]
    rfl
  have ht : volume belt ≤ 1 := by
    rw [belt,Real.volume_Ioo]
    exact ENNReal.ofReal_le_one.mpr (by linarith only)
  have hi : Measurable (fun z : ℝ × ℝ => F (bend z.2)) :=
    hm.comp (bend_measurable.comp measurable_snd)
  rw [hp,lintegral_prod _ hi.aemeasurable]
  simp only [lintegral_const,Measure.restrict_apply_univ]
  exact (mul_le_of_le_one_right bot_le ht).trans (bend_law F)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {G : Ground H} {ξ : ℝ → H}
    {T R d C : ℝ}

local notation "𝓜" => planeNet G.net

theorem reading_allow (m : Seamless 𝓜) (hr : Corner.Rotations G ξ) (v : Vacuum (ξ T))
    (hR : R ≤ 1/100) (hd : d ∈ Ioc (0:ℝ) (1/8)) (hc : 0 ≤ C)
    (he : Bridge.Interior (ξ T) 𝓜 R C) (e : ℝ) (hh : e^2 = 1) :
    ∃ (j : Frame) (a c : ℝ), j.hand = e ∧ -(3/4:ℝ) ≤ j.base 0 ∧ a ≤ -4 ∧
      Allow (fun z => Bridge.reading (ξ T) 𝓜 j R a c d (bend z.2)) (14*d*C) := by
  obtain ⟨j,a,b,c,hj,hf,hp,hu⟩ := he e hh
  have hm := reading_measurable m hr v hf hR a c hd.1.le
  have h := hd.1
  exact ⟨j,a,c,hj,hf,hp.1.2,by positivity,_,
    (hm.comp (bend_measurable.comp measurable_snd)).aemeasurable,.of_forall fun _ => le_rfl,
    (bend_average _ hm).trans (reading_price m v hf hR hp hd hc hu)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Rail
end
