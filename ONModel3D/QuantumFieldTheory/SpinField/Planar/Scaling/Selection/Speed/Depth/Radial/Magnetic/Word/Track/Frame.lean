module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Track.Paid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Track.Start
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Collar.Select

/-! A step can be invoked at any moving position. Its support and collar limits are measured in the current lattice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Track

open Critical Reference Finset WordJet
open Stress.Fixed.Construction.Mesh.Root
open Block (width center)
open Recovery.Layer.Band.Tree (combine power extract)
open Recovery.Letter (Word)
open Meet.Reading (project)
open Meet.Separation (transition)
open Magnetic.Word.Cluster (Cell)
open Magnetic.Word.Cross (Place Full Push)
open Magnetic.Word.Random (Kernel)
open Magnetic.Word.Latent (Gate Joint crop add triple stage outcome)
open scoped Classical

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J] {m h N D : ℕ}
    {K : Channel (width m) A} {S : Finset Site} {a : Cell}
    (hc : Meet.Mixing.Interior K) (hs : K.support (a.rim h) ⊆ S)

open Magnetic.Word.Collar (Guard Guards Guarded charge)
open NonGaussian MeasureTheory Real Filter
open Magnetic.Word.Random (Paid)
open scoped Topology

variable [Nonempty A] [MeasurableSpace A] [StandardBorelSpace A] {q : Letters A}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {ε C c : ℝ} {k B d M : ℕ}
local notation "R" => Meet.Terminal.rule hc

open Magnetic.Word.Collar (radius Bill)
open Magnetic.Word.Probe (Reads)
open Magnetic.Word.Survey (sparseCost Ancestor)
open PowerSeries
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Reference.Expansion ℕ A X} {s d₀ n p : ℕ} {i : ℤ} {x : X}
    {l : Filter ℕ} {j T : ℕ → ℕ} {z : ℕ → ℤ → Letters A}
    {C₀ R₀ S₀ : ℝ}

def Room (B j : ℕ) (a : Cell) (h : ℕ) (S : Finset Site) : Prop :=
  j^3 ≤ h ∧ (a.cost h:ℝ) ≤ exp (B*(j:ℝ)) ∧ ‖a.z‖ ≤ exp (B*(j:ℝ)) ∧
    S ⊆ box (Probe.size B j)

def Local (K : Channel (width m) A) (z : Letters A) (U : ℤ → Reference.Expansion ℕ A X)
    (k p M B s j : ℕ) (i : ℤ) :=
  ∀ x : X, ‖x‖ ≤ 1 → ∀ (a : Cell) (h : ℕ) (S : Finset Site), Room B j a h S →
  ∀ hs : K.support (a.rim h) ⊆ S, ∀ {I J : Type} [Fintype I] [Fintype J]
    (F : Kernel (↥S → A) I) (G : Kernel ((↥S → A) × (↥(a.rim h) → A)) J),
    Sides m a h F G →
    let Y := report hs
    let D := triple Y (F.along Prod.fst) G
    let W := stage Y (F.along Prod.fst) G U s i x
    ∑ y, outcome z D y * |coeff k ((W y).defect 0)|^p ≤ Collar.base j^M

def RealStep (K : Channel (width m) A) (z : Letters A) (M B j : ℕ) :=
  ∀ (a : Cell) (h : ℕ) (S : Finset Site), Room B j a h S →
  ∀ hs : K.support (a.rim h) ⊆ S, ∀ {I J : Type} [Fintype I] [Fintype J]
    (F : Kernel (↥S → A) I) (G : Kernel ((↥S → A) × (↥(a.rim h) → A)) J),
    Sides m a h F G →
    Shield.mix univ (outcome z (triple (report hs) (F.along Prod.fst) G))
      Prod.fst Ring.swap (Collar.base j^M)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Track
end
