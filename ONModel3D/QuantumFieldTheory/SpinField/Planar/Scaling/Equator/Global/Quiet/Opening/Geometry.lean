module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Opening.Crossing
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Price.Shape
import Mathlib.Tactic.Linarith

/-! The slit may be arbitrarily narrower than the tip boxes.
Distances to both far sets are controlled by the box width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Opening

open Set
open Price
open UniqueCFT.Entropy

def lip (B : Set ℂ) (R r v w : ℝ) := slit B w ∩ edge B R r v

variable {R r v w e d : ℝ} {b : Prop} {A B T : Set ℂ} (g : Shape R r d b A B T)

theorem window_slit (hb : Sweep.Window B) (w : ℝ) : Sweep.Window (slit B w) :=
  ⟨hb.measurable.inter (isOpen_lt Complex.continuous_re.abs continuous_const).measurableSet,
    hb.bounded.subset inter_subset_left⟩

private theorem wider (hw : w ≤ v) : slit B w ⊆ slit B v :=
  fun _ hz => ⟨hz.1,lt_of_lt_of_le hz.2 hw⟩

include g

theorem slit_inside (he : e*(4*r) ≤ d*r) :
    slit B (e*(4*r)) ⊆ Arm.Slot.seam (4*r) e := by
  intro z hz
  have hh := ((g.section_mem z (lt_of_lt_of_le hz.2 he)).mp hz.1).2.1
  exact Arm.Slot.mem_seam.mpr ⟨Arm.Opening.disk.mpr
    (by linarith only [hh,g.outer]),abs_lt.mp hz.2⟩

theorem middle_gap (hv : 2*v ≤ d*r) (hw : w ≤ v) :
    ∀ z ∈ slit B w \ lip B R r v w, ∀ x ∈ Bᶜ, v ≤ dist z x := by
  intro z hz x hx
  have h : ¬ (‖z‖ < R+v ∨ R+2*r-v < ‖z‖) :=
    fun h' => hz.2 ⟨hz.1,wider hw hz.1,h'⟩
  apply le_of_not_gt
  intro h₁
  obtain ⟨_,he,hi⟩ := g.inner_point hv (wider hw hz.1) h₁
  obtain ⟨hl,hu⟩ := abs_lt.mp he
  push Not at h
  exact hx (hi (by linarith only [h.1,hu]) (by linarith only [h.2,hl]))

theorem lip_gap (hv : 2*v ≤ d*r) :
    ∀ z ∈ lip B R r v w, ∀ x ∈ A ∪ T ∪ ((B \ slit B w) \ prior B R r v w),
      v ≤ dist z x := by
  intro z hz x hx
  apply le_of_not_gt
  intro h
  obtain ⟨hx',he,_⟩ := g.inner_point hv hz.2.1 h
  rcases hx with (ha|ht)|hx
  · exact (hx'.trans_le hv).not_ge ((g.start x ha).trans (le_abs_self _))
  · exact (hx'.trans_le hv).not_ge (by linarith only [g.finish x ht,neg_le_abs x.re])
  have hu : |z.re| < v := hz.2.1.2
  obtain ⟨hl,hh,_⟩ := (g.section_mem z (by linarith only [hu,hv,abs_nonneg z.re])).mp hz.1.1
  obtain ⟨ha,hb⟩ := abs_lt.mp he
  apply hx.2
  refine ⟨hx.1,?_⟩
  rcases hz.2.2 with h₁ | h₂
  · have hf : |‖x‖-R| < 2*v := abs_lt.mpr (by
      constructor <;> linarith only [ha,hb,h₁,hl])
    exact .inl (.inl (near_tip hx' hf))
  have hf : |‖x‖-(R+2*r)| < 2*v := abs_lt.mpr (by
    constructor <;> linarith only [ha,hb,h₂,hh])
  exact (near_tip hx' hf).imp_left Or.inr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Opening
end
