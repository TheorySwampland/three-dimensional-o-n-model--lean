module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Short.Rounding
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Short.Program

/-! At a fixed depth the unweighted short-template readings are
simple on each shape, uniformly in the choice of the visit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Short

open Critical Network Diagram Cut Magnetic.Word.Geometry
open Finset
open Signal (Simple Mark Part step)
open scoped Classical

variable {κ : Type} [Fintype κ] [DecidableEq κ] {F : Flow.Frame κ}
    {a b : ℝ} (τ : Spacing) (Δ : ℝ) (c : κ → Eliminate.Label a b →₀ ℝ)
    (d : κ → Eliminate.Sample.Exterior →₀ ℝ)
    {X : Type}

def ordinary (p : ℕ → ℕ → List Mark → X → WordJet.Direction)
    (i j : ℕ) (t : F.Tone) (w : Multiset (Atom (Contact.form t))) : X → WordJet.Direction :=
  p i j (code τ (step F j) F.period F.ratio.val (scene t) w)

def slot (p : ℕ → ℕ → List Mark → X → WordJet.Direction)
    (i j : ℕ) (t : F.Tone) (x : X) (u : Contact.Slot t) : WordJet.Direction :=
  (diagram τ c d Δ (Contact.form t)).slot (ordinary τ p i j t) u x

def read (p : ℕ → ℕ → List Mark → X → WordJet.Direction)
    (i j : ℕ) (t : F.Tone) : X → WordJet.Direction :=
  Contact.read Δ (unitCoeff τ Δ c) (unitCoeff τ Δ d) (slot τ Δ c d p) i j t

def view (F : Flow.Frame κ) (j : ℕ) (p : ℕ → ℕ → List Mark → X → WordJet.Direction)
    (s : Shape) (x : Data s) (i : ℕ) : X → WordJet.Direction :=
  (diagram τ c d Δ s).series (fun w =>
    p i j (code τ (step F j) F.period F.ratio.val x w)) F.protect F.ratio.val x

theorem simple_view (hA : 2 ≤ F.protect) (hB : F.protect^2 < F.ratio.val)
    (j : ℕ) (p : ℕ → ℕ → List Mark → X → WordJet.Direction) (s : Shape) :
    Simple fun x : Drawing F.protect F.ratio.val s => view τ Δ c d F j p s x.val :=
  Signal.series (diagram τ c d Δ s) hA hB
    (p := fun x w i => p i j (code τ (step F j) F.period F.ratio.val x.val w))
    fun w => (simple_code τ _ _ w).map (fun v i => p i j v)

theorem finite_read (hA : 2 ≤ F.protect) (hB : F.protect^2 < F.ratio.val)
    (p : ℕ → ℕ → List Mark → X → WordJet.Direction) (j D : ℕ) :
    (Set.range fun t : Part F D => fun i => read τ Δ c d p i j t.val).Finite :=
  Signal.finite_on hA hB (U := view τ Δ c d F j p)
    (simple_view τ Δ c d hA hB j p) D

theorem measurable_read (hA : 2 ≤ F.protect) (hB : F.protect^2 < F.ratio.val)
    (p : ℕ → ℕ → List Mark → X → WordJet.Direction)
    (A C : ℝ) (s j k : ℕ) (x : X) :
    Measurable ((Layer.region F.size A C j).indicator
      (fun t => PowerSeries.coeff k (read τ Δ c d p s j t x))) :=
  (Signal.measurable_on hA hB (U := view τ Δ c d F j p)
    (simple_view τ Δ c d hA hB j p) (fun f => PowerSeries.coeff k (f s x))).indicator
      (Layer.measurable_region F.measurable_tone A C j)

variable [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem graded_slot {p : ℕ → ℕ → List Mark → X → WordJet.Direction}
    (hp : ∀ s j w, Arm.Graded (p s j w)) (s j : ℕ) (t : F.Tone) (u : Contact.Slot t) :
    Arm.Graded (fun x => slot τ Δ c d p s j t x u) :=
  (diagram τ c d Δ (Contact.form t)).slot_graded (ordinary τ p s j t) (fun _ => hp _ _ _) u

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Short
end
