module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Leaf.Clip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Load
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Entry.Sample
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Compute each calibrated leaf from just its own ring inputs, marker and reference pair. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Leaf

open Filter Finset Real WordJet PowerSeries
open scoped Classical Topology

variable {k j d : ℕ} {r C₀ δ y H : ℝ} {v : Direction}

open Critical Reference
open Survey (Index sites included Record Output singleDraw)
open Meet.Erase (inputs rows)
open Meet.Reading (project)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Profile (Panel base unitSeries)

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {b : ℕ} (K : Channel (width b) A) (Y : Signal.Mark → ℕ × Finset Site)
    (m : Fin 2 → A → ℝ) (U : ℤ → Expansion ℕ A X) (s : ℕ) (n : ℤ) (x : X)
    (a : Signal.Mark) (w : List Signal.Mark) {S : Finset Site}
local notation "V" => Survey.support K Y a
local notation "G" => Profile.test U s n
local notation "P" => Survey.panel K Y m w
local notation "R" => fun i : Index w => Y (w.get i)

theorem inside : Entry.support K (Y a) ⊆ V :=
  fun _ h => mem_insert.mpr (.inr (mem_insert.mpr (.inr (mem_insert.mpr (.inr h)))))

def marginal (o : Entry.Output A (Y a)) : (↥(V) → A) → ℝ :=
  fun y => (Entry.sample K (Y a) (inside K Y a)).prob y o

def pair : (↥(V) → A) → ℝ :=
  fun y => m 0 (y ⟨0,by simp [Survey.support]⟩) *
    m 0 (y ⟨Survey.axis a.2.1,by simp [Survey.support]⟩)

def marked (o : Entry.Output A (Y a)) : (↥(V) → A) → ℝ :=
  fun y => marginal K Y a o y * m a.2.2 (y ⟨a.1,by simp [Survey.support]⟩)

def raw (o : Entry.Output A (Y a)) : Direction :=
  let g := G (marginal K Y a o)
  let h := G (pair K Y m a)
  let z := G (marked K Y m a o)
  (unitSeries g x * referenceRoot (unitSeries h x))⁻¹ *
    (C ((base g * Real.sqrt (base h))⁻¹) * z x)

def forecast (k : ℕ) (r C₀ δ : ℝ) (o : Entry.Output A (Y a)) : Direction :=
  clip k r C₀ δ (raw K Y m U s n x a o)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Leaf
end
