module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Family.Terminal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Forward

/-! Uniform analyticity through the finite opening recursion and the final shell and bulk operators. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Family

open Filter
open scoped Classical Topology NNReal ENNReal

variable {V B E F G : Type}
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {δ : V → B} {f : V → ℝ → E} {g : V → ℝ → F}

open Network Network.Flow
open Acceleration.Start
open Acceleration.Start.Transfer

open MeasureTheory
open Letter.Period.Magnetic (N)

variable {κ : Type} {Φ : Frame κ} {c K : ℝ}
    (T : Tuning κ) (R : ℝ) (a : Wide) (hc : 1 ≤ c)
    {z : V → ℝ → Table.Map Flow.Family} {u : V → ℝ → Transfer.Vector Φ}
    {A : V → ℝ → Transfer.Dual Φ} {D : V → ℝ → Bool → Kernel}

theorem opened (hz : Across δ z) (hu : Across δ u) (ha : Across δ A) (n : ℕ) (j : Bool) :
    Across δ (fun i t => Transfer.opened Φ T R a hc (z i t) (u i t) (A i t) n j) := by
  have ht (j : Bool) := terminal T R hc (hz.linear (extend Φ a)) hu j
  induction n generalizing j with
  | zero => exact ht j
  | succ n ih =>
    simp only [Transfer.opened]
    exact Across.select (blocked_meas Φ)
      ((Across.const δ c).smul (Across.select (inside_meas Φ)
        (split R a j true ih hz ha) (split R a j false ih hz ha))) (ht j)

theorem action {L : V → ℝ → Table.Map ℕ}
    (hz : Across δ z) (hu : Across δ u) (ha : Across δ A) (hL : Across δ L) :
    Across δ (fun i t => Transfer.action Φ T R a hc (z i t) (u i t) (A i t) (L i t)) := by
  have h := opened T R a hc hz hu ha T.depth false
  exact Across.select (measurable_clear Φ) h
    (Across.times (hL.linear (N.pre (exponent Φ) (measurable_exponent Φ)))
      (Across.comp Across.fixed h))

theorem halo (Φ : Frame κ) (hK : 0 ≤ K) (c : ℝ)
    {L : V → ℝ → Table.Map ℕ} {U : V → ℝ → Kernel}
    (hL : Across δ L) (hU : Across δ U) :
    Across δ (fun i t => Shell.halo Φ T hK c (L i t) (U i t)) :=
  Across.comp Across.fixed (Across.times
    (hL.linear (N.pre Prod.snd (measurable_snd : Measurable (Prod.snd : Shell.Level → ℕ))))
      (Across.comp Across.fixed (Across.comp Across.fixed hU)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Family
end
