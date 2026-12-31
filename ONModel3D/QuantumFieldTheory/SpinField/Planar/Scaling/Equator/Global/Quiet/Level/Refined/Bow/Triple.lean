module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Split
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The middle cap of a short great-circle triple contains the
intersection of the endpoint caps. Doubling an increment therefore
leaves just the two-wing defect and the small cap replacements. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow

open Real Set
open Latitude (belt widths)
open Loop (patch)

def arm (z : ℝ × ℝ) (p φ : ℝ) := cap z p φ ∪ cap z 0 0

theorem middle {z : ℝ × ℝ} (hz : z ∈ patch) {p : ℝ} (hp : p ∈ Icc 0 (1/100)) :
    cap z p π ∩ cap z p 0 ⊆ cap z 0 0 := by
  intro y hy
  let w := Level.orbit z • y
  have he : Latitude.height p π w + Latitude.height p 0 w = 2*cos p*Latitude.height 0 0 w := by
    simp only [Latitude.height,sin_pi,cos_pi,sin_zero,cos_zero]
    ring
  have ha : cos z.2 < Latitude.height p π w := hy.1
  have hb : cos z.2 < Latitude.height p 0 w := hy.2
  have hs : z.2 ∈ widths := hz.2
  have hc := cos_pos_of_mem_Ioo (show z.2 ∈ Ioo (-(π/2)) (π/2) from
    ⟨by linarith only [hs.1,pi_gt_three],by linarith only [hs.2,pi_gt_three]⟩)
  have hd := cos_pos_of_mem_Ioo (show p ∈ Ioo (-(π/2)) (π/2) from
    ⟨by linarith only [hp.1,pi_gt_three],by linarith only [hp.2,pi_gt_three]⟩)
  change cos z.2 < Latitude.height 0 0 w
  apply lt_of_mul_lt_mul_left _ hd.le
  linarith only [ha,hb,he,mul_le_of_le_one_left hc.le (cos_le_one p)]

theorem overlap {z : ℝ × ℝ} (hz : z ∈ patch) {p : ℝ} (hp : p ∈ Icc 0 (1/100)) :
    arm z p π ∩ arm z p 0 = cap z 0 0 := by
  ext y
  constructor
  · rintro ⟨ha|ha,hb|hb⟩
    · exact middle hz hp ⟨ha,hb⟩
    · exact hb
    · exact ha
    exact ha
  exact fun hy => ⟨.inr hy,.inr hy⟩

def bridge (F : Set ℂ → ℝ) (z : ℝ × ℝ) (p : ℝ) :=
  F (join z p π 0) - F (arm z p π ∪ arm z p 0)

theorem twice {z : ℝ × ℝ} {p : ℝ} {F : Set ℂ → ℝ} (hz : z ∈ patch) (hp : p ∈ Icc 0 (1/100))
    (hl : F (arm z p π) = F (join z (p/2) π 0))
    (hr : F (arm z p 0) = F (join z (p/2) π 0))
    (ha : F (cap z p π) = F (cap z 0 0))
    (hb : F (cap z (p/2) π) = F (cap z 0 0)) :
    rise F z p π 0 - 2*straight F z p =
      bridge F z p - defect F (arm z p π) (arm z p 0) := by
  rw [straight,rise,rise,bridge,defect,overlap hz hp,hl,hr,ha,hb]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow
end
