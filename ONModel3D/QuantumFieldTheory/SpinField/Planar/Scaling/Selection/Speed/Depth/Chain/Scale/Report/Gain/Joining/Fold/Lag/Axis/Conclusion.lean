module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Axis.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Band.Outcome

/-! Connect both physical field bounds to the same frame, measured rear, volume, and sequence of insertions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Axis

open Finset Network Critical Reference WordJet PowerSeries Filter
open Network.Flow.Mark (Book)
open Relay
open Meet.Weight (actual)
open Real (exp)
open scoped Classical Topology

variable {κ ι X I : Type} [Fintype κ]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : Flow.Frame κ} (b : Book κ)
    (E : ℕ → ℕ → List Signal.Mark → X → X → Direction)
    {l : Filter ℕ} {w J : ℕ → ℝ} {T : ℕ → ℕ}

def field (F : Flow.Frame κ) (b : Book κ)
    (E : ℕ → ℕ → List Signal.Mark → X → X → Direction) (s : ℕ) (x y : X) :
    Band.Field κ :=
  fun j i c k => observable b E s j (scale F i j) c x y k

omit [NormedSpace ℝ X] in
theorem estimated
    (hs : ∀ k, Band.Secured l T (field F b E) F k)
    (ht : ∀ k K, 1 ≤ K → Band.Started l T (field F b E) F K k) :
    Estimated l T F b E :=
  fun k => Band.outcome (hs k) (ht k)

variable [Fintype ι] [Fintype I]
    [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [FiniteDimensional ℝ X] {N : Flow.Tuning κ} {r : ℕ} {o : F.Tables} {V : Flow.Family → ℝ}

theorem conclusion (B : F.Solvable ι N r o V)
    (u : Module.Basis I ℝ X) (hu : ∀ i, ‖u i‖ ≤ 1) (he : F.ends = b.ends)
    (hs : ∀ k, Band.Secured l (actual w J) (field F b E) F k)
    (ht : ∀ k K, 1 ≤ K → Band.Started l (actual w J) (field F b E) F K k) :
    RefinedField l w J (column u B E) ∧ Lag.Growth l w J (column u B E) := by
  have h := estimated b E hs ht
  exact ⟨entrance B h he u hu,growth B h he u hu⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Axis
end
