module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Signal.Tone
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact.Factor

/-! Feed a single array of ordinary readings into every retained
moment and every pair in the Gram matrices. This verifies the full
measurability requirement without hypotheses on the array. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Signal

open Critical Network Diagram Cut
open MeasureTheory Finset
open scoped Classical

variable {κ : Type} [Fintype κ] [DecidableEq κ] {F : Flow.Frame κ}
    {a₁ a₂ b₁ b₂ : ℝ} (Δ : ℝ) (c : κ → Eliminate.Label a₁ a₂ →₀ ℝ)
    (d : κ → Eliminate.Label b₁ b₂ →₀ ℝ)
    {X : Type} {Y : Type*}

def step (F : Flow.Frame κ) (j : ℕ) : Spacing :=
  ⟨(F.period^j)⁻¹,inv_pos.mpr (pow_pos F.period_pos _)⟩

def view (F : Flow.Frame κ) (j : ℕ) (p : Y → List Mark → X → WordJet.Direction)
    (s : Shape) (x : Data s) (y : Y) : X → WordJet.Direction :=
  (scheme Δ c d s).series (fun w => p y (code (step F j) F.period F.ratio.val x w))
    F.protect F.ratio.val x

theorem simple_view (hA : 2 ≤ F.protect) (hB : F.protect^2 < F.ratio.val)
    (j : ℕ) (p : Y → List Mark → X → WordJet.Direction) (s : Shape) :
    Simple fun x : Drawing F.protect F.ratio.val s => view Δ c d F j p s x.val :=
  series (scheme Δ c d s) hA hB
    (p := fun x w y => p y (code (step F j) F.period F.ratio.val x.val w))
    fun w => (simple_code _ _ w).map (fun v y => p y v)

def slotAt (p : ℕ → ℕ → List Mark → X → WordJet.Direction)
    (s j : ℕ) (t : F.Tone) (x : X) (u : Contact.Slot t) : WordJet.Direction :=
  (scheme Δ c d (Contact.form t)).slot
    (fun w => p s j (code (step F j) F.period F.ratio.val (Geometry.scene t) w)) u x

theorem finite_read (hA : 2 ≤ F.protect) (hB : F.protect^2 < F.ratio.val)
    (j D : ℕ) (p : ℕ → ℕ → List Mark → X → WordJet.Direction) :
    (Set.range fun t : Part F D => fun s => Contact.read Δ c d
      (slotAt Δ c d p) s j t.val).Finite :=
  finite_on hA hB (U := view Δ c d F j (fun s => p s j))
    (simple_view Δ c d hA hB _ _) D

theorem measurable_read (hA : 2 ≤ F.protect) (hB : F.protect^2 < F.ratio.val)
    (p : ℕ → ℕ → List Mark → X → WordJet.Direction)
    (A C : ℝ) (s j k : ℕ) (x : X) :
    Measurable ((Layer.region F.size A C j).indicator
      (fun t => PowerSeries.coeff k (Contact.read Δ c d (slotAt Δ c d p) s j t x))) :=
  (measurable_on hA hB (U := view Δ c d F j (fun r => p r j))
    (simple_view Δ c d hA hB _ _) (fun f => PowerSeries.coeff k (f s x))).indicator
      (Layer.measurable_region F.measurable_tone A C j)

variable [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem graded_slotAt {p : ℕ → ℕ → List Mark → X → WordJet.Direction}
    (hp : ∀ s j w, Arm.Graded (p s j w)) (s j : ℕ) (t : F.Tone) (u : Contact.Slot t) :
    Arm.Graded (fun x => slotAt Δ c d p s j t x u) :=
  (scheme Δ c d (Contact.form t)).slot_graded
    (p := fun w => p s j (code (step F j) F.period F.ratio.val (Geometry.scene t) w))
    (fun _ => hp _ _ _) u

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Signal
end
