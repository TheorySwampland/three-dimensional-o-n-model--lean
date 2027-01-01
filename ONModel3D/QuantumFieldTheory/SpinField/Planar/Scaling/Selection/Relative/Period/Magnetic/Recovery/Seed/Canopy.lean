module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Shoot
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Pitch

/-! All active descendants of a parent fit in its assigned local cube, uniformly in the generation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed

open MeasureTheory Network Network.Flow
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open Placement (Layout)
open Flow.Slot (Mass)
open scoped Topology Classical

variable {κ : Type} {F : Network.Flow.Frame κ} {u q v s b : ℝ} {k n : ℕ}
    {L : Layout F u u k} {S : Set (Point 2)} {a c : Spacing}

open UniqueCFT.Rigidity.Arc (Jet)
open Initial.Place (act compose)
open Mark.Tree (nodes)
open Recovery.Local (letter multiply)
open Flow.Slot (point)
open Finset

variable {η : Wide} {P : Probes n F u} {R : Family → Jet ℂ n}
    {t : ℕ} {O : Family}


open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Full (Child probability)
variable {J : Type} [Fintype J] {m d : ℕ} {l : ℝ}
    {X D : Finset Site} {K : Reference.Channel (width m) J}

variable {A : Layout F q q (Report.zone m l).card}

theorem Cells.crown_fits (h : Cells m 1 (Full.position m l) A) (d : ℕ) :
    Contained q q (pitch m d) (crown m l d) := by
  induction d with
  | zero =>
    intro z hz
    rw [crown_zero,mem_singleton] at hz
    simp [hz,pitch]
  | succ d ih =>
    exact h.contained (Y := fun _ => crown m l d) (fun _ => ih) (parent_shift m l d)

structure Canopy (F : Network.Flow.Frame κ) (q : ℝ) (m : ℕ) (l : ℝ) where
  stage : ∀ d, Layout F q q (crown m l d).card
  grid : ∀ d, OnGrid (crown m l d) (stage d) (pitch m d)

def Cells.canopy (h : Cells m 1 (Full.position m l) A) (hq : q < 1/2)
    (hp : ∃ p : ℤ, (width m:ℝ) = F.period^p) : Canopy F q m l :=
  let e := fun d => grid_layout F hq (pitch_pos m d) (pitch_small m d)
    (pitch_period d hp) (h.crown_fits d)
  ⟨fun d => (e d).choose,fun d => (e d).choose_spec⟩


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
