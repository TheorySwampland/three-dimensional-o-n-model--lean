module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Gather
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Restriction

/-! At the last turn the first column is the undelayed insertion,
and all remaining columns coincide with the previous ones at half
weight. Subtract the shift before solving for the entire sequence. -/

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

theorem delayed_equation
    (hs : Modulo l w u (R k) (Series.apply (turns A k) (R 0)))
    (he : Close l w (R k) (Move.read inject U + Move.read delay (R 0))) :
    Modulo l w u (Series.apply (matrix k A) (R 0)) (Move.read inject U) := by
  have h := (hs.symm.trans (he.modulo _)).sub
    ((Move.fixed_action delay (R 0)).modulo u)
  rw [add_sub_cancel_right] at h
  exact ((apply_sub _ _ _).symm.modulo _).trans h

variable [CompleteSpace X] [CompleteSpace K]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ → E →L[ℝ] K →L[ℝ] K} {c : ℕ → ℝ} {D : Family ℕ X E}

theorem update (hm : ∀ n, ‖m n‖ ≤ c n) (hc : Summable c)
    (hw : PositiveScale l w)
    (hu : BoundedCoeff l u) (ho : (fun n => origin (u n)) =O[l] w)
    (hA : BoundedCoeff l A) (h₀ : Tendsto (fun n => origin (A n)) l (𝓝 0))
    (hU : BoundedCoeff l U) (hlim : Tendsto (fun n => origin (U n)) l (𝓝 U₀))
    (hP : Evaluates l w A (period_power k) P)
    (hv : BoundedCoeff l (R 0))
    (hs : ∀ j < k, ∃ q : Family ℕ X Y,
      BoundedCoeff l (R j) ∧ BoundedCoeff l q ∧
      Translates l w (fun n => origin (u n)) (R j) q ∧
      Close l w (R (j+1)) (Series.apply (step A) (Move.transfer q u)))
    (he : Close l w (R k) (Move.read inject U + Move.read delay (R 0)))
    (hD : BoundedCoeff l D)
    (hdec : Close l w U (Series.apply (Move.read (Flow.gather hm hc) D) (R 0))) :
    Modulo l w u U (gather_update hm hc D U P) :=
  assemble hm hc hw hA h₀ hU hlim (eval_matrix hA hw.zero k) hP hv
    (delayed_equation (transported hw hu ho hA hs) he) hD hdec

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold
end
