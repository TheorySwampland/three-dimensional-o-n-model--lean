module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Current.Insert.Slot
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Arm.Grow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Read.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Gram
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Drive

/-! An insertion reads the two original diagrams and the independently timed inverse at the inner sphere. No perturbation direction has yet been applied to the full template color. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Current.Insert

open Filter Finset Network
open Network.Flow (Frame Wide Tuning Hulled)
open Network.Flow.Joint.Change (solution)
open Network.Flow.Joint.Density (solution_rates unknown_form)
open scoped Classical Topology
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1024
set_option maxRecDepth 5100

variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι] {F : Frame κ}
    {o : F.Tables} {N : Tuning κ} {r : ℕ} {V : Flow.Family → ℝ}
    (s : F.Solvable ι N r o V) {α u : Wide} {τ : ℝ}
variable {δ ε ρ : ℝ}
open Real (exp)
open Time (Margin)
open Meet Selection.Path Selection.Path.Series Move
open Meet.Resolvent (Sequence)
open Network.Flow.Joint.Density (bridgeMatrix)
open PowerSeries (coeff)
open WordJet (Direction)

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l : Filter ℕ} {w : ℕ → ℝ} {v : Family ℕ X X}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))}
    {q : Family ℕ X (Table.Map F.Tone)}

def phase (F : Frame κ) (p : Hulled) : ℤ := F.octave p.2.2.val

def step (F : Frame κ) (p : Hulled) (j : ℤ) := Time.back F.long (phase F p) j

def active (F : Frame κ) (p : Hulled) (j : ℤ) :=
  Time.index F.long (phase F p) (step F p j) = j

def value (Z : Flow.Family → Direction) (G : Matrix κ κ Direction) (p : Hulled) (m : ℕ)
    (i : ι) : Direction :=
  ∑ c, PowerSeries.C (s.spread (c,i)) * Limb.grow F Z (fun _ => G) p.1 p.2 m c

def normal (F : Frame κ) (α : Wide) (τ : ℝ) (p : Hulled) (j : ℤ) :=
  (τ^j.natAbs * (τ^(phase F p).natAbs)⁻¹ * (F.placed 1).level α (Flow.Room.tag p))⁻¹

def row (α : Wide) (τ : ℝ)
    (R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ))))
    (q : Family ℕ X (Table.Map F.Tone)) (t n : ℕ) (x : X) (a j : ℤ) (p : Hulled) (i : ι) :
    Direction :=
  if active F p j then
    PowerSeries.C (normal F α τ p j) *
      value s (Read.word o α R q t n x a)
        (Arm.inverse (bridgeMatrix F (Read.word o α R q t n x (a+j)) 0)) p (step F p j) i
  else 0

def Reads (l : Filter ℕ) (w : ℕ → ℝ) (α : Wide) (τ ρ ε : ℝ)
    (R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ))))
    (q : Family ℕ X (Table.Map F.Tone)) (A : Family ℕ X (Table.Map (Slot ι))) : Prop :=
  (∀ t n x a j p i, ¬ active F p j → A t n x (a,j,p,i) = 0) ∧
  ∀ B : ℝ, ∀ᶠ t in l, ∀ n k, k ≤ n → ∀ x (a j : ℤ) p i, |(a:ℝ)| ≤ B*window w t →
    |(j:ℝ)| ≤ B*window w t → Time.extent F p ≤ B*window w t → Flow.Room.Terminal F F.bound p →
    A t k (fun _ => x) (a,j,p,i) =
      pay F ρ ε a p * coeff k (row s α τ R q t n x a j p i)

def Record (l : Filter ℕ) (w : ℕ → ℝ) (v : Family ℕ X X) (h : Margin F δ) (α : Wide)
    (R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ))))
    (q : Family ℕ X (Table.Map F.Tone)) : Prop :=
  ∀ {ε ρ : ℝ} (hε : 0 < ε) (hρ : ρ ∈ Set.Ioo (0:ℝ) 1),
    ∃ A Z : Family ℕ X (Table.Map (Slot ι)), BoundedCoeff l A ∧
      Evaluates l w q (sample s h α hρ hε) Z ∧ Modulo l w v A Z ∧
      Reads s l w α (Time.discount F δ) ρ ε R q A

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Current.Insert
end
