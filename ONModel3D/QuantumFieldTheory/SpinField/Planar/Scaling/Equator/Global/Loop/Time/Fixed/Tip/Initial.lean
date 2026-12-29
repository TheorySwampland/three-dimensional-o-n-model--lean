module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Tip.Range
import Mathlib.Tactic.Linarith

/-! For a fixed positive angular band the initial moment differs from
half the straight signal by a multiple of the local budget. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed

open MeasureTheory Real Filter Set
open UniqueCFT.Selection UniqueCFT.Selection.Loop
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open scoped Topology

open StatisticalMechanics
open NonGaussian (betaChi)
open Plane (entropy)
open Solo (signal q)
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {α p x : ℝ}


variable {a b δ : ℝ}

theorem initial (hν : IsFreeBoundaryState betaChi ν) (hp : 0 < p)
    (hx : exp x ≤ 1/16) (hδ : 0 < δ) (ha : 2*δ ≤ a) (hab : 2*a ≤ b)
    (hb : 4*b ≤ exp x) (t : ℝ) :
    |single (entropy ν) (exp t) b a -
      (straightLog (entropy ν) t - pairLog (entropy ν) t)/2| ≤
        60*(δ/exp x)^(-p)*budget (entropy ν) p x t := by
  obtain ⟨_,_,hc,_,hw⟩ := Prior.rectangle
  have hs := Plane.strip hν
  have hf := Plane.reflection hν
  have hi := Radial.unit_force (Plane.box hν) hs hf (Probe.Straight.Side.exterior hν) hc hw
  have ha' : a ∈ Ioc (0:ℝ) (1/4) :=
    ⟨by linarith only [ha,hδ],by linarith only [hx,hb,hab]⟩
  have hh := single_mid hs hf hi ha' t
  have hmid : |single (entropy ν) (exp t) (2*a) a -
      (straightLog (entropy ν) t - pairLog (entropy ν) t)/2| ≤
        12*(δ/exp x)^(-p)*budget (entropy ν) p x t := by
    rw [hh,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)).trans
      (diagonal hν hp hx hδ (by linarith only [ha,hδ])
        (by linarith only [hab,hb,ha,hδ]) t)
  have h₁ := cut_range hν hp hx hδ
    (show δ ≤ 3*a/2 by linarith only [ha,hδ])
    (show δ ≤ 2*a - 3*a/2 by linarith only [ha]) (by linarith only [hab,hb]) t
  have h₂ := cut_range hν hp hx hδ
    (show δ ≤ 3*a/2 by linarith only [ha,hδ])
    (show δ ≤ b - 3*a/2 by linarith only [ha,hab]) hb t
  have h₃ := single_loss hs hf hi (exp_pos t) ha'.1 hab (by linarith only [hb,hx])
  rw [abs_le] at hmid h₁ h₂ ⊢
  constructor <;> linarith only [hmid.1,hmid.2,h₁.1,h₂.2,h₃.1,h₃.2]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed
end
