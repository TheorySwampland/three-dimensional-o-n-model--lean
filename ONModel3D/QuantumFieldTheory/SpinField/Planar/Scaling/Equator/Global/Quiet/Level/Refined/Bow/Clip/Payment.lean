module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Clip.Leaves
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Leg
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A terminal price is applied four times per region. No
measurability of the intermediate readings is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Clip

open Real Set
open Latitude (widths belt)
open Bow.Fan (Chart)
open Loop (patch)

def Payment (C w l A : ℝ) (F : Readout) (t : ℝ × ℝ → ℝ) :=
  ∀ U V : Region, Listed t U → Listed t V →
    (∀ θ ∈ belt, Terminal.Cut 16 C θ w l (sectionAt U θ) (sectionAt V θ)) →
    Bounds A (fun z => F z (V z) - F z (U z))

variable {C β w l A : ℝ} {g : Family} {X Y S : Region} {t : ℝ × ℝ → ℝ} {F : Readout}

theorem Payment.step (h : Payment C w l A F t) {U V : Region}
    (hu : Listed t U) (hv : Listed t V) (hi : Listed t (fun z => U z ∩ V z))
    (hc : ∀ θ ∈ belt, let I := sectionAt (fun z => U z ∩ V z) θ; Terminal.Cut 16 C θ w l I (sectionAt U θ) ∧
                      Terminal.Cut 16 C θ w l I (sectionAt V θ)) :
    Bounds (A+A) (fun z => F z (U z) - F z (V z)) := by
  have h₁ := h _ _ hi hu (fun θ ht => (hc θ ht).1)
  have h₂ := h _ _ hi hv (fun θ ht => (hc θ ht).2)
  exact (h₁.sub h₂).congr fun _ _ => (sub_sub_sub_cancel_right ..).symm

theorem Payment.compare (h : Payment C w l A F t)
    (hx : leaf C β w l g X Y S) (hn : notes t w g S) :
    Bounds (4*A) (fun z => F z (S z) - F z (last w g S z)) := by
  obtain ⟨hs,h₁,h₂,hi,hj⟩ := hn
  have hk := h.step hs h₁ hi fun θ ht =>
    (hx.1 θ ht).pair (hx.2 θ ht).1 ((hx.2 θ ht).1.fits w _) (.inl rfl) (hx.2 θ ht).2.1
  have hl := h.step h₁ h₂ hj fun θ ht =>
    (hx.1 θ ht).pair (hx.2 θ ht).1
      (((hx.2 θ ht).1.fits w _).trim (hx.1 θ ht) (.inl rfl)) (.inr rfl) (hx.2 θ ht).2.2
  exact ((hk.add hl).weaken (show A+A+(A+A) ≤ 4*A by linarith)).congr fun _ _ =>
    (sub_add_sub_cancel ..).symm

def expense (F : Readout) (X Y : Region) (z : ℝ × ℝ) := defect (F z) (X z) (Y z)

theorem last_inter (w : ℝ) (g : Family) (X Y : Region) (z : ℝ × ℝ) :
    last w g (fun z => X z ∩ Y z) z = last w g X z ∩ last w g Y z :=
  Edge.clip_inter

theorem last_union (w : ℝ) (g : Family) (X Y : Region) (z : ℝ × ℝ) :
    last w g (fun z => X z ∪ Y z) z = last w g X z ∪ last w g Y z :=
  Edge.clip_union

theorem Payment.cost (h : Payment C w l A F t) (hx : All C β w l g X Y)
    (hn : Labels t w g X Y) :
    Bounds (16*A) (fun z => expense F X Y z - expense F (last w g X) (last w g Y) z) := by
  have hh := (((h.compare hx.left hn.1).add (h.compare hx.right hn.2.1)).sub
    (h.compare hx.union hn.2.2.2)).sub (h.compare hx.inter hn.2.2.1)
  refine (hh.weaken (show 4*A+4*A+4*A+4*A ≤ 16*A by linarith)).congr fun z _ => ?_
  rw [last_inter,last_union]
  unfold expense defect
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Clip
end
