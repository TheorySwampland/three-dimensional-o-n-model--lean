module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Tip.Single
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Tip.Loss
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Real.Pi.Bounds

/-! Compare the same initial arc inside two different isolated shoulders.
The projected cut is past the initial arc and still inside both apertures. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed

open MeasureTheory Real Filter Set
open UniqueCFT.Selection UniqueCFT.Selection.Loop
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open scoped Topology

open Radial (cut equalForce)
open UniqueCFT.Entropy.Sweep.Shoulder

variable {S : Finset Sweep.Site → ℝ} {M a r b : ℝ}

theorem single_loss (hs : StripEntropy S M) (hf : Inner.FlipInvariant S)
    (hi : Fillet.UnitForce S (1/2)) (hr : 0 < r) (ha : 0 < a) (hab : 2*a ≤ b)
    (hb : b ≤ 1/2) :
    single S r (2*a) a - single S r b a ∈ Icc 0
      (2*r*(cut S r b (3*a/2) - cut S r (2*a) (3*a/2))) := by
  have h₂ : 2*a ∈ Ioc (0:ℝ) (1/2) := ⟨by positivity,hab.trans hb⟩
  have h₃ : b ∈ Ioc (0:ℝ) (1/2) := ⟨h₂.1.trans_le hab,hb⟩
  have hu : 3*a/2 ≤ 2*a := by linarith only [ha]
  have hπ : b < π := by linarith only [hb,pi_gt_three]
  apply clip_loss S (stripCeiling S/2) hr.le ha.le le_rfl
    (by linarith only [hu,hab,hb,pi_gt_three])
    ((Radial.Arc.integrable hs _ _).mono_set (Icc_subset_Icc_right hu))
    ((Radial.Arc.integrable hs _ _).mono_set (Icc_subset_Icc_right (hu.trans hab)))
    (Radial.Arc.ray_mono hs hf hi hr h₂ h₃ hab)
  intro θ hθ
  rw [Radial.Arc.p,Radial.Arc.p,point_rise hr.le (hab.trans_lt hπ)
    (show θ ∈ Icc 0 (2*a) from ⟨hθ.1,hθ.2.trans hu⟩),
    point_rise hr.le hπ (show θ ∈ Icc 0 b from ⟨hθ.1,hθ.2.trans (hu.trans hab)⟩)]
  exact TwoSided.pressure_antitone hs.submod hs.site (left_measurableSet _ _)
    (left_measurableSet _ _) (left_antitone r h₂.1 hab hπ) _


open StatisticalMechanics
open NonGaussian (betaChi)
open Plane (entropy)
open Solo (signal q)
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {α p x : ℝ}


theorem cut_range (hν : IsFreeBoundaryState betaChi ν) (hp : 0 < p)
    (hx : exp x ≤ 1/16) {u : ℝ} (ha : 0 < a) (hl : a ≤ u)
    (hr : a ≤ b-u) (hu : 4*b ≤ exp x) (t : ℝ) :
    |exp t * cut (entropy ν) (exp t) b u -
      (straightLog (entropy ν) t - pairLog (entropy ν) t)/2| ≤
        12*(a/exp x)^(-p)*budget (entropy ν) p x t := by
  obtain ⟨_,_,hc,_,hw⟩ := Prior.rectangle
  have hi := Radial.unit_force (Plane.box hν) (Plane.strip hν) (Plane.reflection hν)
    (Probe.Straight.Side.exterior hν) hc hw
  have h := Radial.force_ordered (Plane.strip hν) (Plane.reflection hν) hi (le_refl (1/4:ℝ)) t
  have hb : b ≤ 1/4 := by linarith only [hu,hx]
  have h₁ := h.mono a a u (b-u) ha.le hl (by linarith only [ha,hr,hb])
    ha.le hr (by linarith only [ha,hl,hb])
  have h₂ := h.mono u (b-u) b b (ha.trans_le hl).le (by linarith only [ha,hr])
    hb (ha.trans_le hr).le (sub_le_self _ (ha.trans_le hl).le) hb
  rw [show equalForce (entropy ν) t u (b-u) = cut (entropy ν) (exp t) b u by
    rw [equalForce,add_sub_cancel]] at h₁ h₂
  have h₃ : a ≤ b := by linarith only [ha,hl,hr]
  exact abs_le.mpr ⟨(abs_le.mp (diagonal hν hp hx ha le_rfl
    (by linarith only [h₃,hu]) t)).1.trans (sub_le_sub
      (mul_le_mul_of_nonneg_left h₁ (exp_pos _).le) le_rfl),
    (sub_le_sub (mul_le_mul_of_nonneg_left h₂ (exp_pos _).le) le_rfl).trans
      (abs_le.mp (diagonal hν hp hx ha h₃ hu t)).2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed
end
