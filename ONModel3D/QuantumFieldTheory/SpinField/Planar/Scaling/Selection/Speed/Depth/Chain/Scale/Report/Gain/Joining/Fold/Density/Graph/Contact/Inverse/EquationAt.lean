module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Inverse.Equation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Combine

/-! At the measured width, evaluate both delayed rows against the original series. Their difference and the fixed border form the operator in the signed equation. -/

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
local notation "X₀" => (κ ⊕ Fin 2) → ℝ
local notation "D₀" => (Fin r → ℝ) →L[ℝ] (κ ⊕ Fin 2) → ℝ
local notation "U₀" => Both (X →L[ℝ] (κ ⊕ Fin 2) → ℝ)
local notation "T₀" => Table.Map F.Tone
local notation "b₀" => F.slice o α.width
local notation "F₀" => F.put o α.width
local notation "C₀" => X →L[ℝ] (Fin r → ℝ)
variable (s α γ)

def rising (z : Table.Map F.Tone) :=
  Boundary.slice _ α ((Boundary.ladder s s.climb rfl).map (F₀ z))

def resting (z : Table.Map F.Tone) :=
  Boundary.slice _ α ((Boundary.anchor s).map (F₀ z))

omit [Nonempty κ] in
theorem rising_continuous : ContinuousAt (rising s α) (b₀) :=
  (Fold.compose_layer (Boundary.ladder s s.climb rfl).analytic
    (Boundary.slice _ α)).comp_of_eq (Flow.Slot.put_analytic o α _)
      (F.put_slice o α.width) |>.continuousAt

omit [Nonempty κ] in
theorem resting_continuous : ContinuousAt (resting s α) (b₀) :=
  (Fold.compose_layer (Boundary.anchor s).analytic
    (Boundary.slice _ α)).comp_of_eq (Flow.Slot.put_analytic o α _)
      (F.put_slice o α.width) |>.continuousAt

omit [Nonempty κ] in
theorem rows (hw : PositiveScale l w) (hq : BoundedCoeff l q)
    (ho : Tendsto (fun i => origin (q i)) l (𝓝 b₀)) :
    ∃ U V' : Family ℕ X ((U₀) →L[ℝ] U₀),
      Evaluates l w q (fun z => template s α X γ (F₀ z)) U ∧
      Evaluates l w q (fun z => colors s α X γ (F₀ z)) V' ∧
      Evaluates l w q (fun z => equation s α X γ (F₀ z))
        (Move.fixed X (Exterior.roll X γ 0 (Flow.borderBase N.normal)) - U + V') := by
  have ht := Flow.Slot.put_analytic o α (b₀)
  obtain ⟨_,h₁⟩ := (template_analytic s α X γ).comp_of_eq ht (F.put_slice o α.width)
  obtain ⟨_,h₂⟩ := (colors_analytic s α X γ).comp_of_eq ht (F.put_slice o α.width)
  have hu := Evaluates.field h₁ hq ho hw.zero
  have hv := Evaluates.field h₂ hq ho hw.zero
  exact ⟨_,_,hu,hv,Exterior.combine _ hu hv⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Inverse
end
