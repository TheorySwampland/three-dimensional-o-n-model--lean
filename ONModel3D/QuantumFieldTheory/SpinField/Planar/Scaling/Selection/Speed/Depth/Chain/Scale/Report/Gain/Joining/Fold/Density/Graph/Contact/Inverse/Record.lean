module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Inverse.EquationAt
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Power.Ladder
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Line.Point

/-! All the measured rows needed for one contact experiment come from the same translated family. In particular the point row uses exactly the geometric ratio trace used by the source. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Inverse

open Filter Asymptotics Meet Network Resolve Selection.Path Selection.Path.Series
open Network.Flow (Frame Wide Tuning)
open Move (Evaluates)
open Fold.Time (Margin)
open scoped Classical Topology _root_.Ring

set_option maxHeartbeats 3000000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 2048

variable {κ ι X : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [Nonempty κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : Frame κ} {N : Tuning κ} {r : ℕ} {o : F.Tables} {V : Flow.Family → ℝ}
    {s : F.Solvable ι N r o V} {α u : Wide} {γ η δ θ : ℝ}
    {l : Filter ℕ} {w : ℕ → ℝ} {v : Family ℕ X X} {q : Family ℕ X (Table.Map F.Tone)}
    {R : Family ℕ X (X →L[ℝ] Fin r → ℝ)}
    {Y J : Family ℕ X (Both (X →L[ℝ] (κ ⊕ Fin 2) → ℝ))}
    {P : Line.Trace X (κ × κ)} {Z : Line.Trace X (κ × Fin 2)}
local notation "X₀" => (κ ⊕ Fin 2) → ℝ
local notation "D₀" => (Fin r → ℝ) →L[ℝ] (κ ⊕ Fin 2) → ℝ
local notation "U₀" => Both (X →L[ℝ] (κ ⊕ Fin 2) → ℝ)
local notation "T₀" => Table.Map F.Tone
local notation "b₀" => F.slice o α.width
local notation "F₀" => F.put o α.width
local notation "C₀" => X →L[ℝ] (Fin r → ℝ)
open Meet.Resolvent (Sequence)
open Move
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))}
    {J₀ : ℕ → ℝ} {d : ℕ → X}

def Recorded (s : F.Solvable ι N r o V) (α : Wide)
    (l : Filter ℕ) (w : ℕ → ℝ) (v : Family ℕ X X) (q : Family ℕ X (Table.Map F.Tone))
    (T : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))) : Prop :=
  Line.Record l w v q (rising s α) (Power.inward o α T q N) ∧
  Line.Record l w v q (resting s α) (Line.anchor o α T q N) ∧
  Line.Record l w v q (Power.column α (F.geometric s.climb rfl))
    (Power.trace o α T q (N.soft + F.octave F.ends.unit.val) 0)

omit [Nonempty κ] in
theorem recorded (s : F.Solvable ι N r o V) (hf : Flow.Fit F) (hp : F.Paid N F.bound)
    (hs : F.Soft N) (hb : 8 < F.period)
    (hm : ∀ k, Lag.Clock.Motion l w J₀ k T d v) (hT : Period.Forward l w J₀ T v)
    (hq : BoundedCoeff l q) (ht : Translates l w d q (fun i => q (i+1)))
    (ho : Tendsto (fun i => origin (q i)) l (𝓝 b₀)) :
    Recorded s α l w v q T := by
  have hw := (hm 1).positive
  have hJ := (hm 1).common
  have hW : Line.Words l w v o α T q := Line.words o α hm hT hq ht
  have hG : Line.Record l w v q (Power.column α (F.geometric s.climb rfl))
      (Power.trace o α T q (N.soft + F.octave F.ends.unit.val) 0) :=
    Power.geometric s α (N.soft + F.octave F.ends.unit.val)
      hw hJ hm hT hq ht ho hp.long
  exact ⟨Power.inner s α hw hJ hf hp hm hT hq ht ho,
    Line.Words.anchor s hW hw hq ho hf hp hs hb hG,hG⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Inverse
end
