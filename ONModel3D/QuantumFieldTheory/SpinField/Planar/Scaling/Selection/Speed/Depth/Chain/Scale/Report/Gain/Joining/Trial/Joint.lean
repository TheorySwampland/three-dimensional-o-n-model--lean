module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial.Definition

/-! The joint source and its local projection on a finite coarse table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial

open Finset Reference Reflect
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open scoped Classical

variable {Ω Θ U V : Type} [Fintype Ω] [Fintype Θ] {R' R : ℕ}

/-- One fixed pair of boxes, with the genuine record and an independent phase.
Private labels are part of the record. -/
structure Joint (Ω Θ U V : Type) [Fintype Ω] [Fintype Θ] (R' R : ℕ) where
  Q : Law Ω
  θ : Law Θ
  X : Ω → Word U (8*R')
  Y : Ω → Word V (8*R)
  A : Θ → Site → Ω → ℝ

namespace Joint

variable (J : Joint Ω Θ U V R' R) [MeasurableSpace U] [MeasurableSpace V]

/-- Both finite boxes have the required marginals. -/
structure Exact (p : Letters U) (q : Letters V) : Prop where
  fine : ∀ x, (∑ ω with J.X ω = x, J.Q.mass ω) = entries p (box (8*R')) x
  coarse : ∀ y, (∑ ω with J.Y ω = y, J.Q.mass ω) = entries q (box (8*R)) y

/-- True posterior on complete records, conditioned on the coarse box. -/
def posterior (q : Letters V) (y : Word V (8*R)) (W : Ω → ℝ) : ℝ :=
  (∑ ω with J.Y ω = y, J.Q.mass ω * W ω) / entries q (box (8*R)) y

variable [Nonempty V]

/-- Local potential to which the phase-averaged posterior is compared. -/
def target (G : ∀ k, Word V k → ℝ) (L : ℕ) (i : Site) (y : Word V (8*R)) : ℝ :=
  partialField G (3*L) (Reference.shift i (Carrier.extend y))

/-- The two errors in the projection of the joint reading. The offset
is common to all records and cancels on differences. -/
structure Projected [Fintype V] (q : Letters V) (G : ∀ k, Word V k → ℝ)
    (L : ℕ) (a C ε : ℝ) : Prop where
  moment : ∀ i ∈ box (3*R+2*L), ∀ t, J.Q.mean (fun ω => |J.A t i ω|^2) ≤ C
  projection : ∀ i ∈ box (3*R+2*L),
    ∑ y, entries q (box (8*R)) y *
      |J.θ.mean (fun t => J.posterior q y (J.A t i)) - (a + target G L i y)| ≤ ε

end Joint

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial
end
