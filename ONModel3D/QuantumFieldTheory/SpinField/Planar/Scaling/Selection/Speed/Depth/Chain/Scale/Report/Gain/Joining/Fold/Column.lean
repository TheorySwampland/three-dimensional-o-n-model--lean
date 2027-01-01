module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Sweep

/-! A single shifted reading and a decomposition along the negative
arm suffice for the period correction, with the original, unmodified
displacement generating the ideal. -/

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

variable [CompleteSpace X] [CompleteSpace K]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ → E →L[ℝ] K →L[ℝ] K} {c : ℕ → ℝ} {D : Family ℕ X E}
    {V' : Family ℕ X (Flow.Seq (Flow.Column X K))}

theorem column_update (hm : ∀ n, ‖m n‖ ≤ c n) (hc : Summable c)
    (hk : k ≠ 0) (hw : PositiveScale l w)
    (hu : BoundedCoeff l u) (ho : (fun n => origin (u n)) =O[l] w)
    (hA : BoundedCoeff l A) (h₀ : Tendsto (fun n => origin (A n)) l (𝓝 0))
    (hv : BoundedCoeff l V) (hv' : BoundedCoeff l V')
    (ht : Translates l w (fun n => origin (u n)) V V')
    (hlim : Tendsto (fun n => origin (current V n)) l (𝓝 U₀))
    (hP : Evaluates l w A (period_power k) P)
    (hs : Close l w V (Series.apply (step A)
      (Move.transfer (Move.read (advance k) V') u)))
    (hD : BoundedCoeff l D)
    (hdec : Close l w (current V)
      (Series.apply (Move.read (Flow.gather hm hc) D) (track k V 0))) :
    Modulo l w u (current V) (gather_update hm hc D (current V) P) := by
  refine update (R := track k V) hm hc hw hu ho hA h₀ (bounded_linear (Flow.Seq.eval 0) hv)
    hlim hP (bounded_linear (stride k (k-0)) hv) ?_ (track_end hk V) hD hdec
  intro j hj
  refine ⟨track k V' j, bounded_linear (stride k (k-j)) hv, bounded_linear (stride k (k-j)) hv', ?_, sweep j hj hs⟩
  exact translate_read (stride k (k-j)) ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold
end
