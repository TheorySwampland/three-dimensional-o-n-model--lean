module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Widen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact.Joint

/-! One observed width retains the assembled rows and the joint evidence needed for their renewal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Coupling

open Filter Asymptotics Module Meet Network
open Selection.Path (origin)
open Selection.Path.Series (Family)
open Selection.Path.Move (Adjacent)
open Meet.Weight (threshold actual Room)
open scoped Topology

variable {κ X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {F : Flow.Frame κ} {o : F.Tables} {V : Flow.Family → ℝ}
    {l : Filter ℕ} {w J : ℕ → ℝ} {α β γ : Flow.Wide}
    {H Λ : Type*} [NormedAddCommGroup H] {m : ℕ}
    {b : Basis (Fin m) ℝ X} {f : Fin m → MvPowerSeries (Fin m) ℂ}
    {h : X → H} {Z W : X → Table.Map F.Tone} {read : Λ → X} {step : Λ → Λ}
    {x : ℕ → X} {v : Family ℕ X X}
    {r : ℕ → F.Tone → ℝ} {z z' : ℕ → Table.Map F.Tone}
    {p : ℕ → ℕ → F.Tone → X → WordJet.Direction} {C : ℝ}

structure Observed (l : Filter ℕ) (w J : ℕ → ℝ) (F : Flow.Frame κ)
    (β : Flow.Wide) (r : ℕ → F.Tone → ℝ) (z : ℕ → Table.Map F.Tone)
    (p : ℕ → ℕ → F.Tone → X → WordJet.Direction) (C : ℝ)
    (b : Basis (Fin m) ℝ X) (f : Fin m → MvPowerSeries (Fin m) ℂ)
    (h : X → H) (Z : X → Table.Map F.Tone) (read : Λ → X) (step : Λ → Λ)
    (x : ℕ → X) (v : Family ℕ X X) where
  row : ℕ → ℕ → FormalMultilinearSeries ℝ X (Table.Map F.Tone)
  records : Layer.Records l F β.val (Meet.Weight.threshold w J) r z
  matched : Layer.Matches l (Layer.chart F) (Meet.Weight.threshold w J) (Meet.Weight.actual w J)
    (Layer.weigh F β.val (Arm.layers p)) row C
  base : ∀ n, origin (Magnetic.raw (Layer.chart F) z (Meet.Weight.threshold w J) (Meet.Weight.actual w J) row n) = z n
  bounded : BoundedCoeff l v
  shift : ∀ n, origin (v n) = x n
  view : Residue.Observations l b f w h Z read step
    (Magnetic.raw (Layer.chart F) z (Meet.Weight.threshold w J) (Meet.Weight.actual w J) row) v
  adjacent : Adjacent l w x (Magnetic.raw (Layer.chart F) z (Meet.Weight.threshold w J) (Meet.Weight.actual w J) row)
  next : Adjacent l w x v

abbrev Observed.raw (e : Observed l w J F β r z p C b f h Z read step x v) :=
  Magnetic.raw (Layer.chart F) z (Meet.Weight.threshold w J) (Meet.Weight.actual w J) e.row

theorem graph_room (hw : PositiveScale l w) (hJ : Depth.Common l w J) :
    Room l w (Meet.Weight.threshold w J) (Meet.Weight.actual w J) := by
  obtain ⟨h₁,h₂,_⟩ := Weight.separation hw hJ.nonneg hJ.room
  exact Room.of_little hw h₁ h₂ (Eventually.of_forall fun _ => Real.sqrt_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Coupling
end
