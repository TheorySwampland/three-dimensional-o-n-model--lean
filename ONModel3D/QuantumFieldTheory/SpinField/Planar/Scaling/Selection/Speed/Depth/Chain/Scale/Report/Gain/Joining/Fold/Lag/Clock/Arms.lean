module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Clock.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Timed

/-! Project each timed bridge only after forming the full inverse Gram matrix. The insertion uses the lower endpoint of the same arm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Clock

open Finset Meet Selection.Path Selection.Path.Series Network
open Meet.Resolvent (Sequence)

variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {F : Flow.Frame κ} {N : Flow.Tuning κ} {r : ℕ} {o : F.Tables} {V : Flow.Family → ℝ}
    (B : F.Solvable ι N r o V) (u : Flow.Wide)

def arm (l : ℕ) (a c : ι) (θ : ℤ → Table.Map F.Tone) : ℝ :=
  ∑ q : κ × κ, Reconcile.timed B u l q.1 q.2 θ * (B.fold (a,q.1) * B.spread (q.2,c))

theorem arm_const (l : ℕ) (a c : ι) (x : Table.Map F.Tone) :
    arm B u l a c (fun _ => x) = armAt B u l a c x :=
  (Reconcile.armAt_eq B u l a c x).symm

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def actualArms (R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))) (p : Family ℕ X (Table.Map F.Tone))
    (U : ℕ → Family ℕ X (Flow.Column X (ι → ℝ))) (d : ℕ → ℕ)
    (s n : ℕ) (x y : X) (a : ι) : ℝ :=
  ∑ i ∈ range (n+1), ∑ j ∈ range (2*d s), ∑ c,
    jetValue (arm B u j a c ∘ sample R p s n) i x *
      U (j*F.long+F.long) s (n-i) (fun _ => x) y c

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Clock
end
