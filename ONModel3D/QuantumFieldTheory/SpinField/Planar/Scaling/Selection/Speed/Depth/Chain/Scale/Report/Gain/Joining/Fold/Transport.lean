module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Turn
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Transfer

/-! Iterate a one-letter change of base in the same drift ideal.
The next readings can have different truncation depths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold

open Filter Asymptotics Meet Selection.Path Selection.Path.Series
open Move Secant Network
open scoped Topology Ring

variable {X K : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
local notation "W" => X →L[ℝ] X
local notation "C" => Flow.Column X K
local notation "Y" => Flow.Seq (Flow.Column X K)

variable {l : Filter ℕ} {w : ℕ → ℝ} {k : ℕ} {u : Family ℕ X X}
    {U : Family ℕ X (Flow.Column X K)} {U₀ : (Flow.Column X K)} {V : Family ℕ X (Flow.Seq (Flow.Column X K))}
    {A : Family ℕ X (X →L[ℝ] X)} {M : Family ℕ X ((Flow.Seq (Flow.Column X K)) →L[ℝ] (Flow.Seq (Flow.Column X K)))}
    {P : Family ℕ X (Flow.Seq (X →L[ℝ] X))}
    {R : ℕ → Family ℕ X (Flow.Seq (Flow.Column X K))}

theorem trace_turns
    (hb : BoundedCoeff l (step (K := K) A))
    (hs : ∀ j < k, Modulo l w u (R (j+1)) (Series.apply (step A) (R j))) :
    Modulo l w u (R k) (Series.apply (turns A k) (R 0)) := by
  induction k with
  | zero => exact (Series.identity_ok.action (R 0)).symm.modulo u
  | succ j ih =>
    have h := ih fun i hi => hs i (Nat.lt_succ_of_lt hi)
    exact (hs j (Nat.lt_succ_self _)).trans
      ((h.right (ContinuousLinearMap.id ℝ (Y →L[ℝ] Y)) hb).trans
        ((chain_apply (step A) (turns A j) (R 0)).symm.modulo u))

variable [CompleteSpace K]

theorem transported (hw : PositiveScale l w)
    (hu : BoundedCoeff l u) (h₀ : (fun n => origin (u n)) =O[l] w)
    (hA : BoundedCoeff l A)
    (hs : ∀ j < k, ∃ q : Family ℕ X Y,
      BoundedCoeff l (R j) ∧ BoundedCoeff l q ∧
      Translates l w (fun n => origin (u n)) (R j) q ∧
      Close l w (R (j+1)) (Series.apply (step A) (Move.transfer q u))) :
    Modulo l w u (R k) (Series.apply (turns A k) (R 0)) := by
  have hb := (eval_step (K := K) (w := w) hA).bounded
  refine trace_turns hb fun j hj => ?_
  obtain ⟨q,hr,hq,ht,he⟩ := hs j hj
  exact (he.modulo u).trans ((ht.transfer_modulo hr hq hu h₀ hw).right
    (ContinuousLinearMap.id ℝ (Y →L[ℝ] Y)) hb)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold
end
