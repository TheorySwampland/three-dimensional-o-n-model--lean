module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Recenter.Differential
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Recenter.Iterate

/-! Transport the derivative of every selected backward argument by differentiating the full translation, before replacing its coefficients in the inserted measurement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Recenter

open Finset Filter Asymptotics Meet Meet.Green Selection.Path Selection.Path.Series
open Selection.Path.Move
open Real (exp)
open scoped Topology

variable {σ : Type*} {f : Filter σ} {a : σ → ℝ} {X : Type} [NormedAddCommGroup X]
    {l : Filter ℕ} {w J : ℕ → ℝ} {b : ℕ} {s i : σ → ℕ}
open Meet.Weight (actual)
open Meet.Resolvent (Sequence)
open Meet.Trajectory (layer)

variable [NormedSpace ℝ X] {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))}
    {v : Family ℕ X X} {p q : Family ℕ X Y} {d : ℕ → X}
    {y : σ → X} {t : σ → ℕ}

open Selection.Path.Secant (derivative)

variable (hw : PositiveScale l w) (hJ : Depth.Common l w J) (hl : l ≤ atTop)
    (hu : Depth.Uniform l w 4) (hn : ∀ n, 0 ≤ w n)
    (hnext : (fun t => w (t+1)) =O[l] w)
    (hR : Meet.Trajectory.Growth l (fun n => layer (R n)))
    (h₀ : ∀ n, R n 0 = 0) (hf : Follows l w J R v)
    (hd : d =O[l] w) (hv : BoundedCoeff l v)
    (hbase : ∀ n, origin (v n) = d n)
    (ht : Tendsto (fun n => origin (v n).derivSeries) l (𝓝 0))
    (htr : Translates l w d v (fun t => v (t+1)))

include hw hJ hl hu hn hnext hR h₀ hf hd hv hbase ht htr
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

theorem tangent (h : Span f l w b s i)
    (hy : y =O[f] (w ∘ s)) {ξ : σ → X} (hξ : ξ =O[f] fun _ => (1:ℝ)) :
    Agree f (w ∘ s)
      (fun m u => jet (derivative (row R s i)) m (fun u => d (s u) + y u) u (ξ u))
      (fun m u => jet (derivative (row R (fun u => s u+1) i)) m y u (ξ u)) := by
  have ht' : Tendsto (fun u => s u+1) f l := (Contact.shifted hw hJ le_rfl).comp h.visit
  refine derivative_agree (d := fun u => d (s u-i u)) (h.scale hw)
    (h.control hw hR h.visit) (h.control hw hR ht') ((hd.comp_tendsto h.visit).add hy) hy ?_ hξ
  intro z hz N
  filter_upwards [iterate hw hJ hl hu hn hnext hR h₀ hf hd hv hbase ht htr h (hy.add hz) N]
    with m hm
  refine hm.congr_left fun u => ?_
  simp only [error,point,jet,row,Pi.add_apply,add_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Recenter
end
