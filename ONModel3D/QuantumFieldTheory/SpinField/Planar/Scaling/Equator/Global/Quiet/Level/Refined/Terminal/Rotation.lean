module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Cap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Reading.Average

/-! Every rotation uses the same pair of separated error disks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal

open Set Filter Metric Real
open Physical (arc thickness)
open UniqueCFT.Entropy.Sweep
open ArcLoop (projection distance_sq)
open scoped Classical Topology

variable {z w : ℂ} {s t h κ r : ℝ}

open Reading (roll)

def center (s κ : ℝ) (b : Bool) := (rotation (Circle.exp (-s))).symm (tip κ b)

theorem compare (hk : κ ∈ Ioo (1:ℝ) 2) (hh : 0 < h) (hu : h ≤ 1/12) (s : ℝ) :
    roll s (ends κ h) ⊆ roll s (arc 0 h κ) ∧
    roll s (arc 0 h κ) \ roll s (ends κ h) ⊆
      closedBall (center s κ true) (3*h) ∪ closedBall (center s κ false) (3*h) := by
  refine ⟨preimage_mono (covers hh.le _),?_⟩
  rintro z ⟨hz,he⟩
  let U := rotation (Circle.exp (-s))
  obtain ⟨b,hb⟩ := located (z := U z) hk hz he
  have hw : z ∈ closedBall (center s κ b) (3*h) := by
    rw [mem_closedBall,← U.dist_map,show U (center s κ b) = tip κ b from
      U.apply_symm_apply _]
    exact cap_near hu b hb
  cases b
  · exact .inr hw
  exact .inl hw

theorem separation (hk : κ ∈ Ioo (1:ℝ) 2) (s : ℝ) :
    2/3 < dist (center s κ true) (center s κ false) := by
  rw [center,center,LinearIsometryEquiv.dist_map]
  exact apart hk

theorem centered (s h κ : ℝ) :
    roll s (ends κ h) = arc s s κ ∪ arc (h+s) (h+s) κ := by
  rw [ends,Reading.roll_union,Reading.roll_arc,Reading.roll_arc,zero_add]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal
end
