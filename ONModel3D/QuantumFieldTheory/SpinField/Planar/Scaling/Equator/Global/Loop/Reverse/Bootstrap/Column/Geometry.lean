module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Narrow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Tube.Box.Rectangle
import Mathlib.Tactic.Linarith

/-! # Three rectangles along the unmeasured diameter

Once the two circular caps have been measured, one centered rectangle
covers the interior of the column. Two disjoint rectangles cover its
ends. Each end is separated from both the opposite end and the remote
part of the box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Reverse.Bootstrap.Column

open MeasureTheory Set Filter Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Partition
open Window.Pulse Arm.Slot Arm.Buffer Arm.Opening

variable {S : Finset Sweep.Site → ℝ} {Λ : ℕ → Finset Sweep.Site}
    {R : ℕ → Finset Sweep.Site → Finset Sweep.Site → ℝ}
    {C d a l r e : ℝ} {ω : Circle × ℂ} {z : ℂ}

structure Layout (r a l e : ℝ) : Prop where
  radius : 0 < r
  width : 0 < e
  relation : a = 8*e
  depth : a ≤ 1/8
  inside : a ≤ l

namespace Layout

variable (h : Layout r a l e)

include h

theorem thickness : 0 < e*r := mul_pos h.width h.radius

theorem control : 64*(e*r) ≤ r := by
  linarith only [mul_le_mul_of_nonneg_right h.depth h.radius.le,
    congrArg (fun x : ℝ => x*r) h.relation]

theorem core_in (hz : z ∈ core r a e) :
    InRectangle (-(e*r)) (-r+4*(e*r)) (2*(e*r)) (2*r-8*(e*r)) z := by
  obtain ⟨hd,h₁,h₂⟩ := mem_seam.mp hz.1
  have hy : |z.im| ≤ r - a/2*r := not_lt.mp fun hx => hz.2 ⟨hz.1,hd,hx⟩
  rw [h.relation,abs_le] at hy
  exact ⟨h₁.le,by linarith only [h₂],by linarith only [hy.1],by linarith only [hy.2]⟩

theorem core_out (hz : z ∉ prior r a e ∪ (seam r e ∪ rest r a e)) :
    Outside (-(e*r)) (-r+4*(e*r)) (2*(e*r)) (2*r-8*(e*r)) (e*r) z := by
  rw [union_comm,complete,disk] at hz
  unfold Outside
  by_contra! hx
  have hu : |z.re| < 2*(e*r) := abs_lt.mpr
    ⟨by linarith only [hx.1],by linarith only [hx.2.1]⟩
  have hv : |z.im| < r-3*(e*r) := abs_lt.mpr
    ⟨by linarith only [hx.2.2.1],by linarith only [hx.2.2.2]⟩
  exact hz ((Complex.norm_le_abs_re_add_abs_im z).trans_lt (by linarith only [hu,hv,h.thickness]))

theorem top_in (hz : z ∈ lip r a e) (hs : 0 ≤ z.im) :
    InRectangle (-(e*r)) (r-4*(e*r)) (2*(e*r)) (4*(e*r)) z := by
  obtain ⟨hd,h₁,h₂⟩ := mem_seam.mp hz.1
  have hy : r - a/2*r < |z.im| := hz.2.2
  rw [h.relation,abs_of_nonneg hs] at hy
  have hu : z.im < r := (le_abs_self _).trans_lt hd.1
  exact ⟨h₁.le,by linarith only [h₂],by linarith only [hy],by linarith only [hu]⟩

theorem bottom_in (hz : z ∈ lip r a e) (hs : ¬ 0 ≤ z.im) :
    InRectangle (-(e*r)) (-r) (2*(e*r)) (4*(e*r)) z := by
  obtain ⟨hd,h₁,h₂⟩ := mem_seam.mp hz.1
  have hy : r - a/2*r < |z.im| := hz.2.2
  rw [h.relation,abs_of_neg (lt_of_not_ge hs)] at hy
  have hu : -z.im < r := (neg_le_abs _).trans_lt hd.1
  exact ⟨h₁.le,by linarith only [h₂],by linarith only [hu],by linarith only [hy]⟩

theorem far (hz : z ∉ prior r a e ∪ (seam r e ∪ cap r l))
    (hx : |z.re| < 2*(e*r)) (hy : |z.im| < 2*r) : |z.im| ≤ r-8*(e*r) := by
  have hu : 8*(e*r) ≤ l*r := by
    have ht := h.inside
    rw [h.relation] at ht
    linarith only [mul_le_mul_of_nonneg_right ht h.radius.le]
  have hl := abs_lt.mp (hx.trans_le (by linarith only [hu,h.thickness] : 2*(e*r) ≤ l*r))
  have hd : z ∈ D r := Classical.byContradiction fun hm =>
    hz (.inr (.inr ⟨mem_strip.mpr ⟨hy,hl⟩,hm⟩))
  have hk : z ∈ keep r e := Classical.byContradiction fun hm => hz (.inr (.inl ⟨hd,hm⟩))
  refine not_lt.mp fun hm => hz (.inl ⟨hk,hd,?_⟩)
  change r - a*r < |z.im|
  rw [h.relation,mul_assoc]
  exact hm

theorem top_out (hz : z ∉ prior r a e ∪ (seam r e ∪ cap r l)) :
    Outside (-(e*r)) (r-4*(e*r)) (2*(e*r)) (4*(e*r)) (e*r) z := by
  unfold Outside
  by_contra! hx
  have hf := h.far hz (abs_lt.mpr ⟨by linarith only [hx.1],by linarith only [hx.2.1]⟩)
    (abs_lt.mpr (by constructor <;> linarith only [hx.2.2.1,hx.2.2.2,h.control,h.thickness]))
  linarith only [hx.2.2.1,hf,le_abs_self z.im,h.thickness]

theorem bottom_out (hz : z ∉ prior r a e ∪ (seam r e ∪ cap r l)) :
    Outside (-(e*r)) (-r) (2*(e*r)) (4*(e*r)) (e*r) z := by
  unfold Outside
  by_contra! hx
  have hf := h.far hz (abs_lt.mpr ⟨by linarith only [hx.1],by linarith only [hx.2.1]⟩)
    (abs_lt.mpr (by constructor <;> linarith only [hx.2.2.1,hx.2.2.2,h.control,h.thickness]))
  linarith only [hx.2.2.2,hf,neg_le_abs z.im,h.thickness]

theorem bottom_remote (hs : 0 ≤ z.im) :
    Outside (-(e*r)) (-r) (2*(e*r)) (4*(e*r)) (e*r) z :=
  .inr (.inr (.inr (by linarith only [hs,h.thickness,h.control])))

end Layout

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Reverse.Bootstrap.Column
end
