module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Leg.Bound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Passing the unfilled region down the tangent to the next panel -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Leg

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

open Step.Jump
variable {s t : ℝ}

def room (r s : ℝ) := {z : ℂ | 0 < z.re ∧ z.re < 6*s*r ∧ |z.im-r| < 8*s*r}

structure Fit (r s : ℝ) (Z A B : Set ℂ) : Prop where
  space : room r s ⊆ Z
  target : ∀ z ∈ room r s, z ∈ B → z.im < r
  owed : B \ A ⊆ (panel r s).band
  base : (panel r s).lower ⊆ A
  edge : ∀ z ∈ room r s, z.re ≤ 2*s*r → ‖z‖ < r → z ∈ A

def nextSet (r s : ℝ) (A : Set ℂ) :=
  (A \ (panel r s).zone) ∪ ((panel r s).zone \ (panel r s).upper)

theorem zone_room (hr : 0 < r) (hs : 0 < s) : (panel r s).zone ⊆ room r s := by
  intro z hz
  obtain ⟨h₁,h₂,h₃⟩ := (zone ..).mp hz
  exact ⟨by linarith only [h₁,mul_pos hs hr],h₂,h₃⟩

theorem room_mono (hr : 0 < r) (h : t ≤ s) : room r t ⊆ room r s := by
  rintro z ⟨h₀,h₁,h₂⟩
  have he := mul_le_mul_of_nonneg_right h hr.le
  exact ⟨h₀,by linarith only [h₁,he],by linarith only [h₂,he]⟩

theorem shrink (hs : 0 < s) : 0 < 5*s/8 ∧ 5*s/8 ≤ s := by
  constructor <;> linarith only [hs]

theorem Fit.step (h : Fit r s Z A B) (hr : 0 < r) (hs : 0 < s) (hu : s ≤ 1/65536) :
    Fit r (5*s/8) Z (nextSet r s A) B := by
  obtain ⟨ht,ht'⟩ := shrink hs
  have hs' := ht'.trans hu
  have hm := room_mono hr ht'
  have h₁ := mul_pos hs hr
  have h₂ := mul_pos (sq_pos_of_pos hs) hr
  refine ⟨hm.trans h.space,fun z hz => h.target _ (hm hz),?_,?_,?_⟩
  · rintro z ⟨hz,hn⟩
    have hw : z ∈ (panel r s).zone := by
      by_cases ha : z ∈ A
      · exact Classical.byContradiction fun he => hn (Or.inl ⟨ha,he⟩)
      exact (h.owed ⟨hz,ha⟩).1
    have hv : z ∈ (panel r s).upper :=
      Classical.byContradiction fun he => hn (Or.inr ⟨hw,he⟩)
    have hy := h.target _ (zone_room hr hs hw) hz
    obtain ⟨hx,hz'⟩ := upper hr hs hu hv hy
    apply band hr ht hs'
    · linarith only [((zone ..).mp hw).1,h₁]
    · linarith only [hx,h₁]
    rw [abs_of_neg (sub_neg.mpr hy)]
    linarith only [hz',h₂]
  · intro z hz
    obtain ⟨hy,hz',hy'⟩ := below hr ht hz
    have hv := hm (zone_room hr ht hz.1.1)
    rcases le_or_gt z.re (2*s*r) with hx|hx
    · have hd := inside hr ht hs' hz.1.1 (hz' (by linarith only [hx,h₁]))
      exact Or.inl ⟨h.edge _ hv hx hd,fun hw => hx.not_gt ((zone ..).mp hw).1⟩
    have hw := (zone ..).mpr ⟨hx,hv.2⟩
    refine Or.inr ⟨hw,fun he => ?_⟩
    obtain ⟨hg,hc⟩ := upper hr hs hu he hy
    have hq := hy' (by linarith only [hx,h₁]) (by linarith only [hg,h₁])
    linarith only [hc,hq,h₂]
  intro z hz hx hd
  have hx' : z.re ≤ 2*s*r := by linarith only [hx,h₁]
  exact Or.inl ⟨h.edge _ (hm hz) hx' hd,fun hw => hx'.not_gt ((zone ..).mp hw).1⟩

theorem next_window (hr : 0 < r) (hs : 0 < s) (hu : s ≤ 1/65536)
    (ha : Sweep.Window A) : Sweep.Window (nextSet r s A) := by
  have hf := (panel_test hr hs hu).regular.measurable
  exact (ha.sdiff (Frame.window_zone _)).union
    ((Frame.window_zone _).sdiff (Frame.window_upper _ hf))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Leg
end
