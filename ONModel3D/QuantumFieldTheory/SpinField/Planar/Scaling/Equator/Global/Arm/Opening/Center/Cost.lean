module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Tilt.Fit
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Restoring the circular interface on both sides of one pole -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening

open Filter MeasureTheory Set
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Partition
open Window.Pulse.Tube (Box)
open Slot Buffer

variable {S : Finset Sweep.Site → ℝ} {Λ : ℕ → Finset Sweep.Site}
    {R : ℕ → Finset Sweep.Site → Finset Sweep.Site → ℝ}
    {r l e a δ η K b C d : ℝ} {z : ℂ} {ω : Circle × ℂ}

open Slot.Step
variable {A B H G X Z : Set ℂ} {F : Frame}
variable {s t : ℝ} {j : Side}

namespace Center

def middle (r l s : ℝ) :=
  (home r l ∩ {z | 0 < z.re}) ∪ (first r l s \ {z | 0 < z.re})

theorem window_middle (r l s : ℝ) : Sweep.Window (middle r l s) := by
  have he : MeasurableSet {z : ℂ | 0 < z.re} :=
    (isOpen_lt continuous_const Complex.continuous_re).measurableSet
  exact Sweep.Window.union ⟨(window_home ..).measurable.inter he,
      (window_home ..).bounded.subset inter_subset_left⟩
    ⟨(window_first ..).measurable.diff he,(window_first ..).bounded.subset sdiff_subset⟩

theorem east (r l s : ℝ) : Tilt.Half .east r l s (first r l s) (middle r l s) := by
  refine ⟨fun _ _ => Iff.rfl,?_,?_⟩
  · exact fun _ hx => ⟨fun h => (h.resolve_right (fun hn => hn.2 hx)).1,fun h => Or.inl ⟨h,hx⟩⟩
  exact fun _ hz => (hz.1.resolve_right fun h => hz.2 h.1).2

theorem west (hr : 0 < r) (hs : 0 < s) (hu : s ≤ 1/65536) (l : ℝ) :
    Tilt.Half .west r l s (middle r l s) (home r l) := by
  refine ⟨?_,fun _ _ => Iff.rfl,?_⟩
  · intro z hx
    have he := (neg_pos.mp hx).not_gt
    exact ⟨fun h => (h.resolve_left (fun hn => he hn.2)).1, fun h => Or.inr ⟨h,he⟩⟩
  intro z hz
  have hx : ¬ 0 < z.re := fun h => hz.2 (Or.inl ⟨hz.1,h⟩)
  have hp : z ∈ home r l \ first r l s :=
    ⟨hz.1,fun h => hz.2 (Or.inr ⟨h,hx⟩)⟩
  have hb := (lost hr hs hu hp).1
  rw [abs_of_nonpos (not_lt.mp hx)] at hb
  change 0 < -z.re
  linarith only [hb,mul_pos hs hr]

theorem cost (hr : 0 < r) (hs : 0 < s) (hu : s ≤ 1/65536) (hl : 7*s ≤ l)
    (hc : 0 < C) (hd : 0 < d) (hw : d ≤ s*r)
    (h : Jump.BoundTo S C d (r/2)) (hm : StripEntropy S b) (he : ExteriorMonotone S) :
    toll S (patch r l) (start r l s) (home r l) ≤ (6400*C + 87040*b*d^2)*s := by
  let g := Tilt.make hs hu
  have ha : first r l s ⊆ patch r l := first_in_patch hr hs hu hl
  have hb : middle r l s ⊆ patch r l :=
    union_subset (inter_subset_left.trans inter_subset_left) (sdiff_subset.trans ha)
  have h₁ := g.bound .east hr hc hd h hm he (window_patch ..) (window_first ..)
    (window_middle ..) ha hb (g.fit .east hr hl (east ..))
  have h₂ := g.bound .west hr hc hd h hm he (window_patch ..) (window_middle ..)
    (window_home ..) hb inter_subset_left (g.fit .west hr hl (west hr hs hu l))
  have ht := test hr hs hu
  have hx : d ≤ (board r s).R := by
    change d ≤ 8/5*s*r
    linarith only [hw,mul_pos hs hr]
  have hy : (board r s).R ≤ r/2 := by
    change 8/5*s*r ≤ _
    linarith only [mul_le_mul_of_nonneg_right hu hr.le,hr]
  have h₃ := (advance hr hs hu hl hm.submod he).trans (h _ ht hx hy)
  rw [show (board r s).e / (board r s).R = 80*s from
    (div_eq_iff ht.width.ne').mpr (by simp only [board]; ring)] at h₃
  rw [Opening.split S _ _ _ (first r l s),
    Opening.split S _ (first r l s) (home r l) (middle r l s)]
  linarith only [h₁,h₂,h₃,mul_pos hc hs]

end Center

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening
end
