module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Ordinary.Close
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Ordinary.Turn

/-! Use the delayed equation after replacing the paired ordinary rows in the drift ideal. The same insertion and the same drift determine the period update. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Ordinary

open Filter Asymptotics Finset Meet Selection.Path Selection.Path.Series Network
open Move
open scoped Topology Ring

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {l : Filter ℕ} {w : ℕ → ℝ}
    {k : ℕ} {v : Family ℕ X X} {P : Family ℕ X (Flow.Seq E)}
    {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    {D : ℕ → Family ℕ X E} {U : ℕ → Family ℕ X (X →L[ℝ] K)}
    {S : Family ℕ X (Flow.Seq (X →L[ℝ] K))}
    {m : ℕ → E →L[ℝ] K →L[ℝ] K} {J : ℕ → ℕ} {r : ℕ}
    [CompleteSpace X] [CompleteSpace K] {c : ℝ}
    {P₀ : Family ℕ X (Flow.Seq (X →L[ℝ] X))} {Q : X →L[ℝ] K}

open Secant

set_option maxHeartbeats 1100000 in
theorem track_action
    (hk : k ≠ 0) (hw : PositiveScale l w)
    (hv : BoundedCoeff l v) (ho : (fun n => origin (v n)) =O[l] w)
    (h₀ : Tendsto (fun n => origin (derivative v n)) l (𝓝 0))
    (hs : BoundedCoeff l S) (hn : BoundedCoeff l (fun n => S (n+1)))
    (ht : Translates l w (fun n => origin (v n)) S (fun n => S (n+1)))
    (hlim : Tendsto (fun n => origin (current S n)) l (𝓝 Q))
    (hP : Evaluates l w (derivative v) (period_power k) P₀)
    (he : Close l w S (Series.apply (Fold.step (derivative v))
      (Move.transfer (Move.read (advance k) (fun n => S (n+1))) v)))
    : Modulo l w v (track k S 0) (Series.apply (Move.read Flow.spread (current S)) P₀) := by
  have hA : BoundedCoeff l (derivative v) := bounded_deriv hv
  refine Fold.folded (u := v) (k := k) (X := X) (K := K) hw hA h₀
    (bounded_linear (Flow.Seq.eval 0) hs) hlim (eval_matrix hA hw.zero k) hP
    (bounded_linear (stride k (k-0)) hs) (Fold.delayed_equation ?_ (track_end hk S))
  refine Fold.transported (R := track k S) hw hv ho hA ?_
  intro j hj
  refine ⟨track k (fun n => S (n+1)) j, bounded_linear (stride k (k-j)) hs,
    bounded_linear (stride k (k-j)) hn, ?_, Fold.sweep j hj he⟩
  exact translate_read (stride k (k-j)) ht

set_option maxHeartbeats 1100000 in
theorem update (hm : ∀ j, ‖m j‖ ≤ (1/2:ℝ)^j*c)
    (hc : Summable (fun j : ℕ => (1/2:ℝ)^j*c)) (hk : k ≠ 0) (hw : PositiveScale l w)
    (hv : BoundedCoeff l v) (ho : (fun n => origin (v n)) =O[l] w)
    (h₀ : Tendsto (fun n => origin (derivative v n)) l (𝓝 0))
    (hs : BoundedCoeff l S) (hn : BoundedCoeff l (fun n => S (n+1)))
    (ht : Translates l w (fun n => origin (v n)) S (fun n => S (n+1)))
    (hlim : Tendsto (fun n => origin (current S n)) l (𝓝 Q))
    (hP : Evaluates l w (derivative v) (period_power k) P₀)
    (he : Close l w S (Series.apply (Fold.step (derivative v))
      (Move.transfer (Move.read (advance k) (fun n => S (n+1))) v)))
    (hD : BoundedCoeff l (D 0))
    (hdec : Modulo l w v (current S) (gather hm hc (D 0) (track k S 0))) :
    Modulo l w v (current S) (gather_update hm hc (D 0) (current S) P₀) := by
  have hh := track_action hk hw hv ho h₀ hs hn ht hlim hP he
  have hb := bounded_linear (p := D 0) (F := E) (G := Flow.Update X K)
    (Flow.gather («W» := X) hm hc) hD
  have h := hh.right (ContinuousLinearMap.id ℝ
    (Flow.Seq (Flow.Column X K) →L[ℝ] Flow.Column X K)) hb
  exact hdec.trans h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Ordinary
end
