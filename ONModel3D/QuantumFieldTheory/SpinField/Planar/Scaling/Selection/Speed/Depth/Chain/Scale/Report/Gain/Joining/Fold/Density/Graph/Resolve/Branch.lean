module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Resolve.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Resolve.Join

/-! Select the negative or nonnegative half at each integer. The zero period occurs exactly once, on the nonnegative side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Resolve

open Filter Finset Asymptotics Meet Network Selection.Path Selection.Path.Series
open Move Secant
open scoped Topology
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1024
set_option maxRecDepth 5400


variable {X G E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ℕ} {w : ℕ → ℝ} {v : Family ℕ X X} {k : ℕ} {θ : ℝ}

open Lag.Ordinary (Encodes)

abbrev Both (E : Type) [NormedAddCommGroup E] := Flow.Seq E × Flow.Seq E

def branch (j : ℤ) : Both E →L[ℝ] E :=
  if j < 0 then
    (Flow.Seq.eval j.natAbs).comp (ContinuousLinearMap.snd ℝ _ _)
  else
    (Flow.Seq.eval j.natAbs).comp (ContinuousLinearMap.fst ℝ _ _)

theorem branch_nat (p q : Flow.Seq E) (j : ℕ) : branch (.ofNat j) (p,q) = p j := by
  rw [branch,ite_eq_right (not_lt.mpr (Int.natCast_nonneg j) : ¬ Int.ofNat j < 0)]
  rfl

theorem branch_neg (p q : Flow.Seq E) (j : ℕ) :
    branch (.negSucc j) (p,q) = q (j+1) := by
  rw [branch,ite_eq_left (by omega : Int.negSucc j < 0)]
  rfl

theorem branch_bound (p : Both E) (j : ℤ) : ‖branch j p‖ ≤ ‖p‖ := by
  rcases p with ⟨p,q⟩
  cases j with
  | ofNat n =>
    rw [branch_nat]
    exact (p.norm_apply _).trans (le_max_left _ _)
  | negSucc n =>
    rw [branch_neg]
    exact (q.norm_apply _).trans (le_max_right _ _)

theorem branch_measured (h : Price θ k) {P Q : Family ℕ X (Flow.Seq E)}
    {Z : ℤ → Family ℕ X E} (hp : Encodes k (fun i => Z (i:ℤ)) P)
    (hq : Encodes k (fun i => Z (-(i:ℤ))) Q) (s n : ℕ) (x : Fin n → X) (j : ℤ) :
    branch j (pair (Move.read (scale h) P) (Move.read (scale h) Q) s n x) =
      θ^j.natAbs • Z j s n x := by
  rw [pair_apply]
  cases j with
  | ofNat i =>
    rw [branch_nat]
    exact scale_read h hp s n x i
  | negSucc i =>
    rw [branch_neg]
    exact scale_read h hq s n x (i+1)

theorem branch_analytic {M : G →L[ℝ] G} (h : IsUnit M)
    (hf : IsUnit (upper X θ M)) (hb : IsUnit (lower X θ M))
    (r : Flow.Column X G) (j : ℤ) :
    branch j (((forward X θ M).prod (backward X θ M)) r) =
      θ^j.natAbs • (Chart.Phase.along M j).comp r := by
  change branch j (forward X θ M r,backward X θ M r) = _
  cases j with
  | ofNat i =>
    rw [branch_nat]
    exact forward_apply hf r i
  | negSucc i =>
    rw [branch_neg]
    exact backward_apply h hb r (i+1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Resolve
end
