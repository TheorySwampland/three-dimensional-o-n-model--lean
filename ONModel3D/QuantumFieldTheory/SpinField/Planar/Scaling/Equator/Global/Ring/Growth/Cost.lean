module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Ring.Growth.Block
import Mathlib.Tactic.Linarith

/-! A vertical cut through the previous block suffices for each extension.
The length of the left rectangle does not enter the diameter bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Ring.Growth

open Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot Reach

def Vertical (S : Finset Sweep.Site → ℝ) (K : ℝ) : Prop :=
  ∀ {s x H : ℝ} {A C T : Set ℂ}, 0 < s → s/2 ≤ H →
    Sweep.Window A → Sweep.Window C → Sweep.Window T →
    (∀ z ∈ A, x+s/2 ≤ z.re ∧ z.re ≤ x+10*s ∧ |z.im| ≤ 8*s) →
    (∀ z : ℂ, |z.re-x| < s/2 → (z ∈ C ↔ |z.im| < H)) →
    (∀ z ∈ C, x ≤ z.re → z.re ≤ x+2*s ∧ |z.im| ≤ 4*s) →
    (∀ z ∈ T, z.re ≤ x-s/2) →
    Disjoint A C → Disjoint T C → charge S A C T ≤ K

variable {S : Finset Sweep.Site → ℝ} {w r l K : ℝ} {P T : Set ℂ}

theorem Vertical.first (h : Vertical S K) (hw : 0 < w) (hl : w ≤ l)
    (ht : Sweep.Window T) (hd : ∀ z ∈ T, z.re < -l) :
    charge S (block (8*w) 0 (8*w)) (block w (-l) 0) T ≤ K := by
  refine h (x := -(w/2)) hw le_rfl (window_block ..) (window_block ..) ht ?_ ?_ ?_ ?_ ?_ ?_
  · rintro z ⟨hz,hx,hy⟩
    exact ⟨by linarith only [hz],by linarith only [hx,hw],by linarith only [hy,hw]⟩
  · intro z hz
    obtain ⟨ha,hb⟩ := abs_lt.mp hz
    exact ⟨fun H => H.2.2, fun hy => ⟨by linarith only [ha,hl],by linarith only [hb],hy⟩⟩
  · rintro z ⟨-,hx,hy⟩ -
    exact ⟨by linarith only [hx,hw],by linarith only [hy,hw]⟩
  · intro z hz
    linarith only [hd z hz,hl]
  · exact Set.disjoint_left.mpr fun _ ha hb => not_lt_of_ge ha.1 hb.2.1
  · exact Set.disjoint_left.mpr fun z hz hc => not_lt_of_ge hc.1 (hd z hz)

theorem Vertical.next (h : Vertical S K) (hw : 0 < w) (hl : w ≤ l)
    (ht : Sweep.Window T) (hd : ∀ z ∈ T, z.re < -l) (hp : Cover w r P) :
    charge S (block (16*r) (8*r) (16*r)) (block w (-l) 0 ∪ P) T ≤ K := by
  have hr := hw.trans_le hp.span
  refine h (x := 6*r) (H := 4*r) hr (by linarith) (window_block ..)
    ((window_block ..).union hp.window) ht ?_ ?_ ?_ ?_ ?_ ?_
  · rintro z ⟨hz,hx,hy⟩
    exact ⟨by linarith only [hz,hr],by linarith only [hx],by linarith only [hy]⟩
  · intro z hz
    obtain ⟨ha,hb⟩ := abs_lt.mp hz
    constructor
    · rintro (hc|hc)
      · linarith only [hc.2.1,ha,hr]
      · linarith only [(hp.outer hc).2.2]
    · intro hy
      exact Or.inr (hp.edge ⟨by linarith only [ha,hr],by linarith only [hb,hr],
        by linarith only [hy]⟩)
  · rintro z (hc|hc) hx
    · linarith only [hc.2.1,hx,hr]
    · obtain ⟨-,ha,hb⟩ := hp.outer hc
      exact ⟨by linarith only [ha],by linarith only [hb]⟩
  · intro z hz
    linarith only [hd z hz,hl,hw,hr]
  · apply Set.disjoint_left.mpr
    rintro z ha (hc|hc)
    · linarith only [ha.1,hc.2.1,hr]
    · exact not_lt_of_ge ha.1 (hp.outer hc).2.1
  · apply Set.disjoint_left.mpr
    rintro z hz (hc|hc)
    · exact not_lt_of_ge hc.1 (hd z hz)
    · linarith only [hd z hz,(hp.outer hc).1,hl,hw]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Ring.Growth
end
