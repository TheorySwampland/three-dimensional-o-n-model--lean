module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Reverse.Secant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Reverse.Pairing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Reverse.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Reverse.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Reverse.Journal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Leakage.Absolute
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Radial.Hard
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Reverse comparison on every translated window

The retained free slope is translated as one function. In particular,
the finite difference of the polygon remainder never pays for a
separate translation of the uncut disk pressure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Reverse

open Filter MeasureTheory Set Real Metric
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.Sweep.Inner UniqueCFT.Entropy.Sweep.Inner.Polygon
open UniqueCFT.Geometry.Polygon

open Window.Pulse
open Probe.Straight (arm)
open Potential (band)
open Potential.Radial (armDifference)
open UniqueCFT.Selection.WingMotion
open UniqueCFT.Entropy.Sweep.Shoulder

variable {S : Finset Sweep.Site → ℝ} {M K : ℝ}

theorem free_measurable (hs : StripEntropy S M) (β : ℝ) :
    Measurable (freeSlope S β) := by
  have hc : Continuous (filletWeight β) := by unfold filletWeight; fun_prop
  have hm : Measurable (Function.uncurry (fun t θ : ℝ =>
      filletWeight β θ * isolated S (exp t) β θ)) :=
    (hc.measurable.comp measurable_snd).mul (measurable_isolated hs
      (measurable_exp.comp measurable_fst) β measurable_snd)
  have hi := hm.stronglyMeasurable.integral_prod_right (ν := volume.restrict (Ioc 0 β))
  have hp : Measurable (pairLog S) := (Probe.Straight.reading_continuous hs).measurable
  have hs₁ : Measurable (straightLog S) := (Probe.Straight.ceiling_continuous hs).measurable
  exact ((hs₁.sub hp).const_mul (tangentFactor β)).sub
    ((((measurable_exp.pow_const 2).const_mul (2:ℝ)).mul hi.measurable).div_const β)

theorem turn_small : Tendsto turn atTop (𝓝[>] (0:ℝ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  exact turn_pos hn

theorem time (hs : StripEntropy S M) (hf : FlipInvariant S) (he : ExteriorDecay S)
    (hK : 0 ≤ K) (hp : ∀ u > 0, u^2 * TwoSided.pressure S (Step.halfDisk u) 0 ≤ K)
    (hG : Probe.Straight.Leakage.Absolute (freeSlope S))
    (hJ : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ t : ℝ,
      IntegrableOn (fun s => J S n (t+s)) (band k) ∧
      (∫ s in band k, |J S n (t+s)|) ≤ C * √(turn n)) :
    Radial.Reverse S := by
  intro a
  obtain ⟨C,hC,hC'⟩ := shift a
  obtain ⟨D,hD,hD'⟩ := drift_bound a
  obtain ⟨G,hG₀,hG'⟩ := hG (a+2)
  obtain ⟨H,hH,hH'⟩ := hJ (a+2)
  let P := volume.real (band (a+1)) * (576*π*K)
  have hP : 0 ≤ P := mul_nonneg measureReal_nonneg (by positivity)
  refine ⟨P + C*H + 4*(2+3*D)*G,?_⟩
  filter_upwards [eventually_ge_atTop 2,hH',turn_small.eventually hG',
    (turn_small.mono_right nhdsWithin_le_nhds).eventually_le_const
      (by norm_num : (0:ℝ)<1/4)] with n hn hh hg hb t v hv hv'
  let b := turn n
  let c := retreat n
  let l := advance n v
  let f := armDifference (arm S) (Tube.reading S) v t
  let g := fun s => freeSlope S b (t+s)
  let j := fun s => J S n (t+s)
  have hpos : 0 < b := (turn_half hn).1
  have hv₁ := hv'.trans (pow_le_one₀ hpos.le (by linarith only [hb] : b ≤ 1))
  have hi : IntegrableOn f (band (a+1)) :=
    Probe.Straight.integrable hs v ⟨hv,hv₁⟩ t (a+1)
  have hg₁ : IntegrableOn g (band (a+1)) := Radial.slope_local hs _ _ _
  have hg₂ : IntegrableOn g (band (a+2)) := Radial.slope_local hs _ _ _
  have hm : Measurable g := (free_measurable hs b).comp (measurable_const.add measurable_id)
  obtain ⟨hl,hl',hc,ho,hr,hr'⟩ := step hn hb hv hv'
  have hl₀ : |l| ≤ 1 := (abs_of_pos hl).le.trans (hl'.trans (by linarith only [hb]))
  obtain ⟨hj₁,hj₂⟩ := hh t
  have hj := hC' j l hl₀ hj₁
  rw [abs_of_pos hl] at hj
  obtain ⟨hi',hd⟩ := hD' g c l hl ho hm hg₂
  have hw := weighted (j := j) (g := drift g c l) (f := f) (p := n*v)
    (e := n*v*(576*π*K*b^3)) hj₁ hi' hi hl₀ (by positivity)
    (fun s => by
      unfold j
      rw [← add_assoc t s l]
      exact point hs hf he hK hp hn hb hv hv' t s)
  change Potential.Radial.signed a g f ≤ _
  rw [signed_eq hg₁ hi]
  refine price hn hpos hb hv hl hl' hc hr hr' hC hG₀ hH hD hP
    ((pair_bound hg₂).trans (hg t))
    (hj.trans (mul_le_mul_of_nonneg_left hj₂ (by positivity)))
    (hd.trans (mul_le_mul_of_nonneg_left (hg t) (by positivity))) ?_
  refine hw.trans_eq ?_
  unfold P b turn
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Reverse
end
