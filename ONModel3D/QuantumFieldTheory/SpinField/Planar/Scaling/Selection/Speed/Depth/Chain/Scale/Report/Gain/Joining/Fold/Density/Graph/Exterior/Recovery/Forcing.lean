module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Recovery.Reader
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Border
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Input.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Dynamic.Gram
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Read.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Ladder
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Contour
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Cancel

/-! The right column has two readings on the same physical shell. The upper one includes the dual pairing at the observed time, and the lower one retains the negative vacuum shell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Recovery

open Filter Finset Network Critical WordJet
open Network.Flow (Frame Wide Tuning Fit Sphere)
open Network.Flow.Mark (Space Book)
open Selection.Path.Series (Family)
open Meet.Resolvent (Sequence)
open Reconcile.Endpoint (length)
open Meet (window depth PositiveScale)
open QFTInfra.Foundation (Point radius)
open Real (exp)
open scoped Classical Topology

variable {κ X : Type} [Fintype κ] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : Frame κ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))}
    {p : Family ℕ X (Table.Map F.Tone)}
    {l : Filter ℕ} {w : ℕ → ℝ} {o : F.Tables} {u : Wide} {b : Book κ}
    {s j k m B : ℕ} {C : ℝ} {x : X}

set_option maxHeartbeats 2000000
set_option maxRecDepth 5600
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 1024

open Resolve
open Selection.Path Selection.Path.Series
open Move
open PowerSeries (coeff)
open Flow.Joint.Density (bridgeMatrix)
open Reconcile.Dynamic (dual)
open scoped Matrix

variable {A : Type} [Fintype A] {N : Tuning κ} {η γ : ℝ}
    {mark : Fin 2 → A → ℝ} {U : ℤ → Reference.Expansion ℕ A X}
    {V : ℕ → ∀ j : ℕ, X → X → (↥(box (j^2)) → A) → Direction}

local notation "Row₀" => (κ ⊕ Fin 1) → ℝ
local notation "History" => Both (X →L[ℝ] (κ ⊕ Fin 1) → ℝ)

def right (F : Frame κ) (b : Book κ) (L : Space Direction →ₗ[Direction] Direction)
    (Y : Sphere → Space Direction →ₗ[Direction] Direction) (z : Point 2)
    (f : Flow.Family → Direction) (T i : ℕ) (t : ℤ) : Row₀ :=
  let G := dual b L
  let D := Word.Arm.inverse (bridgeMatrix F f 0)
  Sum.elim (fun j => coeff i ((Measured.tail F b L G Y (z,F.tone t) T ᵥ* D) j))
    (fun _ => coeff i (-Measured.bare F b L G Y (z,F.tone t) T))

def Observed (l : Filter ℕ) (w : ℕ → ℝ) (N : Tuning κ) (mark : Fin 2 → A → ℝ)
    (U : ℤ → Reference.Expansion ℕ A X)
    (V : ℕ → ∀ j : ℕ, X → X → (↥(box (j^2)) → A) → Direction)
    (b : Book κ) (o : F.Tables) (u : Wide)
    (R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))) (p : Family ℕ X (Table.Map F.Tone))
    (η : ℝ) (J : Family ℕ X (Both (X →L[ℝ] (κ ⊕ Fin 1) → ℝ))) : Prop :=
  ∀ k M : ℕ, ∃ C ≥ (1:ℝ), ∃ m : ℕ, ∀ᶠ B : ℕ in atTop,
    ∀ᶠ D : ℕ in atTop, ∀ᶠ s in l, ∀ x y : X, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
    ∀ a : Reader w b o u R p s (depth w D s) k m B C x, ∀ n ≥ k, ∀ i ≤ k, ∀ t : ℤ,
      |(t:ℝ)| ≤ (B:ℝ) * window w s →
        ‖branch t (J s i (fun _ => x)) y - weight η t • right F b a.L
          (Measured.Input.sphere F N mark U V s (depth w D s) x y)
          a.z (Read.word o u R p s n x t) (depth w B s) i t‖ ≤ w s^M

variable {ι : Type} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [Nonempty κ]
    {r : ℕ} {c : Flow.Family → ℝ} {δ : ℝ}

def Forcing (l : Filter ℕ) (w : ℕ → ℝ) (v : Family ℕ X X)
    (q : Family ℕ X (Table.Map F.Tone)) (h : Time.Margin F δ)
    (H : F.Solvable ι N r o c) (α u : Wide) (θ η : ℝ)
    (R₀ : Family ℕ X (X →L[ℝ] Fin r → ℝ))
    (J : Family ℕ X (Both (X →L[ℝ] (κ ⊕ Fin 1) → ℝ))) : Prop :=
  Meet.BoundedCoeff l J ∧ ∃ B, Evaluates l w q
    (contour X H α u η (source h H α u θ)) B ∧ Modulo l w v J (Series.apply B R₀)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Recovery
end
