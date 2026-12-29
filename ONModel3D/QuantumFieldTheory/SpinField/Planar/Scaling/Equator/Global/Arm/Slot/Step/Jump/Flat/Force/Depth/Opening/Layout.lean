module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Force.Opening.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Force.Depth.Opening.Shape
import Mathlib.Tactic.Linarith

/-! The long panels fit at scale `(M+1)*r`. Their separation
still uses the physical gap `s/4` on the short side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Force.Depth.Opening

open MeasureTheory Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Partition
open Window.Pulse.Tube (Box)

open Force.Opening (Panel)
open Set
variable {M r s : ℝ} {z : ℂ} {V : Set ℂ}

def west (M r s : ℝ) : Panel := ⟨-r,-(M+1/2)*r+s/4,r+r/2-s/4,(M+1/2)*r-s/4⟩
def lowTip (M r s : ℝ) : Panel := ⟨0,-(M+1/2)*r-s/4,s,s/2⟩
def highTip (r s : ℝ) : Panel := ⟨r/2-s/4,-s,s/2,s⟩
def lowRun (M r s : ℝ) : Panel := ⟨s,-(M+1/2)*r-s/4,r/2+s/4-s,(M+1/2)*r+s/4-s⟩

theorem fit (hM : 1 ≤ M) (hr : 0 < r) (hs : 0 < s) (hu : s ≤ r/1024) :
    (west M r s).Fits ((M+1)*r) ∧ (lowTip M r s).Fits ((M+1)*r) ∧
    (highTip r s).Fits ((M+1)*r) ∧ (lowRun M r s).Fits ((M+1)*r) := by
  have hm := mul_le_mul_of_nonneg_right hM hr.le
  have aux {p : Panel} : p.Fits ((M+1)*r) ↔ 0 < p.l ∧ 0 < p.t ∧ p.l ≤ 2*((M+1)*r) ∧ p.t ≤ 2*((M+1)*r) :=
    ⟨fun h => ⟨h.width,h.height,max_le_iff.mp h.bound⟩,
      fun h => ⟨h.1,h.2.1,max_le_iff.mpr h.2.2⟩⟩
  simp only [aux,west,lowTip,highTip,lowRun]
  repeat' first | constructor | linarith only [hr,hs,hu,hm]

theorem retained (hr : 0 < r) (hu : s ≤ r/1024) (h : z ∈ square M r ∪ inner M r s) :
    (west M r s).inside z := by
  unfold Panel.inside InRectangle west
  rcases h with ⟨h₁,h₂,h₃,h₄⟩|⟨⟨h₁,_,_,h₂⟩,h₃,h₄⟩
  · exact ⟨h₁.le,by linarith only [h₂,hu,hr],by linarith only [h₃,hu,hr],
      by linarith only [h₄]⟩
  exact ⟨by linarith only [hr,h₁],by linarith only [h₃],h₄,by linarith only [h₂]⟩

theorem apart (hr : 0 < r) (hs : 0 < s) (hu : s ≤ r/1024)
    (hv : V ⊆ {z : ℂ | r < z.re ∨ z.im < -(M+1)*r}) (h : z ∈ V ∪ outer M r s) :
    (west M r s).out (s/4) z := by
  have hh : r/2 + s/4 ≤ z.re ∨ z.im ≤ -(M+1/2)*r - s/4 := by
    rcases h with h|h
    · rcases hv h with ha|ha
      · exact .inl (by linarith only [ha,hu,hr])
      exact .inr (by linarith only [ha,hu,hr])
    exact h.2
  unfold Panel.out Outside west
  rcases hh with hx|hy
  · exact .inr (.inl (by linarith only [hx,hs]))
  exact .inr (.inr (.inl (by linarith only [hy,hs])))

theorem seam (hz : z ∈ slit M r s) :
    (z.re ≤ r/2+s/4 ∧ -(M+1/2)*r-s/4 ≤ z.im ∧ z.im ≤ -(M+1/2)*r+s/4) ∨
    (r/2-s/4 ≤ z.re ∧ z.re ≤ r/2+s/4 ∧ -(M+1/2)*r-s/4 ≤ z.im) := by
  have hx : z.re < r/2 + s/4 := lt_of_not_ge fun hh => hz.2 (.inr ⟨hz.1,.inl hh⟩)
  have hy : -(M+1/2)*r - s/4 < z.im := lt_of_not_ge fun hh => hz.2 (.inr ⟨hz.1,.inr hh⟩)
  rcases le_total (r/2-s/4) z.re with h|h
  · exact .inr ⟨h,hx.le,hy.le⟩
  exact .inl ⟨hx.le,hy.le,le_of_not_ge fun h' => hz.2 (.inl ⟨hz.1,h,h'⟩)⟩

theorem trunk_inside (h : z ∈ trunk M r s) :
    (lowRun M r s).inside z := by
  unfold Panel.inside InRectangle lowRun
  have hx : s ≤ z.re := le_of_not_gt fun hx => h.2 ⟨h.1,.inl hx⟩
  have hy : z.im ≤ -s := le_of_not_gt fun hy => h.2 ⟨h.1,.inr hy⟩
  have he : z.re ≤ r/2+s/4 ∧ -(M+1/2)*r-s/4 ≤ z.im := (seam h.1).elim
    (fun h => ⟨h.1,h.2.1⟩) (fun h => h.2)
  exact ⟨hx,by linarith only [he],he.2,by linarith only [hy]⟩

theorem trunk_out (hM : 1 ≤ M) (hr : 0 < r) (hs : 0 < s) (hu : s ≤ r/1024) (hz : z ∉ base M r) :
    (lowRun M r s).out (s/4) z := by
  have hm := mul_le_mul_of_nonneg_right hM hr.le
  unfold Panel.out Outside lowRun
  by_contra! hh
  exact hz ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem tip_inside (hM : 1 ≤ M) (hr : 0 < r) (hu : s ≤ r/1024) (h : z ∈ tip M r s) :
    ((lowTip M r s).inside z ∧ (highTip r s).out (s/4) z) ∨ (highTip r s).inside z := by
  have hm := mul_le_mul_of_nonneg_right hM hr.le
  unfold Panel.inside Panel.out InRectangle Outside lowTip highTip
  rcases seam h.1 with ⟨_,h₂,h₃⟩|⟨h₁,h₂,_⟩
  · have hx : z.re < s := h.2.resolve_right (by linarith only [hr,hu,h₃,hm])
    exact .inl ⟨⟨h.1.1.1,by linarith only [hx],h₂,by linarith only [h₃]⟩,
      .inl (by linarith only [hr,hu,hx])⟩
  have hy : -s < z.im := h.2.resolve_left (by linarith only [hr,hu,h₁])
  exact .inr ⟨h₁,by linarith only [h₂],hy.le,by linarith only [h.1.1.2.2.2]⟩

theorem tip_out (hs : 0 < s) (h : z ∉ left M r s ∪ upper r s) :
    (lowTip M r s).out (s/4) z ∧ (highTip r s).out (s/4) z := by
  unfold Panel.out Outside lowTip highTip
  constructor
  · by_contra! hh
    exact h (.inl ⟨abs_lt.mpr ⟨by linarith,by linarith⟩,by linarith⟩)
  by_contra! hh
  exact h (.inr ⟨abs_lt.mpr ⟨by linarith,by linarith⟩,by linarith⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Force.Depth.Opening
end
