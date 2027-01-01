module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Equivariance

/-! The arm decomposition is a close equality before taking the
drift ideal. After the simultaneous solution, the same insertion
column satisfies the weighted update required by the period chart. -/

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

set_option maxHeartbeats 1200000 in
theorem assemble (hm : ∀ n, ‖m n‖ ≤ c n) (hc : Summable c)
    (hw : PositiveScale l w) (hA : BoundedCoeff l A)
    (h₀ : Tendsto (fun n => origin (A n)) l (𝓝 0))
    (hU : BoundedCoeff l U) (hlim : Tendsto (fun n => origin (U n)) l (𝓝 U₀))
    (hM : Evaluates l w A (equation k) M)
    (hP : Evaluates l w A (period_power k) P)
    (hv : BoundedCoeff l V)
    (he : Modulo l w u (Series.apply M V) (Move.read inject U))
    (hD : BoundedCoeff l D)
    (hdec : Close l w U (Series.apply (Move.read (Flow.gather hm hc) D) V)) :
    Modulo l w u U (gather_update hm hc D U P) := by
  have h := folded (u := u) (k := k) (X := X) (K := K) hw hA h₀ hU hlim hM hP hv he
  have hb := bounded_linear (p := D) (F := E) (G := Flow.Update X K)
    (Flow.gather («W» := X) hm hc) hD
  have ht := h.right (ContinuousLinearMap.id ℝ (Y →L[ℝ] C)) hb
  exact (hdec.modulo u).trans ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold
end
