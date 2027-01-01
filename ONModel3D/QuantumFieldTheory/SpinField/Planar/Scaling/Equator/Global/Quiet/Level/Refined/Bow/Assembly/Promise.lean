module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Clip.Fund

/-! Choose the register using just the geometry of the regions.
This selection precedes the choice of the reading and its bounds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Assembly

open Clip (Region Family Fund Labels require_labels)
open Bow.Fan (Chart)

def cost : ℝ := 1000000000000

def Narrow (β w l : ℝ) (X Y : Region) :=
  ∃ g, Clip.All cost β w l g X Y

def Long (β w l : ℝ) (X Y : Region) :=
  ∃ g, Clip.All cost β w l g X Y ∧ Clip.Broad g

def Promise (β w l : ℝ) (P : Readout → ℝ → Prop) :=
  Requires fun t => ∀ F A, 0 ≤ A → Fund F t cost β w l A → P F A

variable {β w l : ℝ} {X Y : Region} {P Q : Readout → ℝ → Prop}

theorem Promise.and (h : Promise β w l P) (k : Promise β w l Q) :
    Promise β w l (fun F A => P F A ∧ Q F A) :=
  (Requires.and h k).mono fun _ hh F A hA hF => ⟨hh.1 F A hA hF,hh.2 F A hA hF⟩

theorem Promise.mono (h : Promise β w l P)
    (he : ∀ F A, 0 ≤ A → P F A → Q F A) : Promise β w l Q :=
  Requires.mono h fun _ hh F A hA hF => he F A hA (hh F A hA hF)

theorem Narrow.low (h : Narrow β w l X Y) :
    Promise β w l (fun F A => Clip.Low A (Clip.expense F X Y)) := by
  obtain ⟨g,he⟩ := h
  exact (require_labels w g X Y).mono fun _ hn _ _ _ hF => (hF g X Y he hn).1

theorem Long.bound (h : Long β w l X Y) :
    Promise β w l (fun F A => Bounds A (Clip.expense F X Y)) := by
  obtain ⟨g,he,hb⟩ := h
  exact (require_labels w g X Y).mono fun _ hn _ _ _ hF => (hF g X Y he hn).2 hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Assembly
end
