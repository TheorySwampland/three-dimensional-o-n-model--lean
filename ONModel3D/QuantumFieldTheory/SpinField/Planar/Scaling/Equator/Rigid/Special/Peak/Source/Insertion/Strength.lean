module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Insertion.Level
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

/-! Limit of the actual source and its direction at a moving point.
The local correction is compared with the measured hole count before
taking its own logarithmic derivative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Insertion

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Profile.Insertion (Frame)
open scoped Topology

open Critical Critical.Interaction NonGaussian
open Selection.Speed (spacing)
open Equator.Quiet.Profile (codim)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {P : FieldLaw 2} {Δ : ℝ} {G : ℕ → Frame} {l : Filter ℕ}
    {x : ℕ → Point 2} {ω W b : ℕ → Point 2 → ℝ} {w a c : ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hP : P ∈ primaryLaws ν S p) (hs : Scales P Δ)
    (hG : ∀ n, (G n).ν = ν) (ht : Tendsto (fun n => (G n).t) atTop atTop)
    (hY : Tendsto (fun n => law ν S (probeUnit ν S p) (spacing (G n).t)) atTop (𝓝 P))
    (hl : l ≤ atTop)
include hν hS hp hP hs hG ht hY hl

theorem source_limit (hW : Tendsto (fun n => W n (x n)) l (𝓝 w))
    (ha : Tendsto (fun n => ω n (x n)) l (𝓝 a)) :
    Tendsto (fun n => (G n).source (W n) (ω n) (x n)) l
      (𝓝 (w * exp (-(3 - Δ) * a))) := by
  have hg := gain_along hν hS hp hP hs ht hY hl (exp_pos a) (continuous_exp.tendsto _ |>.comp ha)
  rw [rpow_def_of_pos (exp_pos a), log_exp, mul_comm a] at hg
  exact (hW.mul hg).congr fun n => by rw [Frame.source, hG]; rfl

theorem source_derivative_limit (hW : Tendsto (fun n => W n (x n)) l (𝓝 w))
    (ha : Tendsto (fun n => ω n (x n)) l (𝓝 a))
    (hb : Tendsto (fun n => b n (x n)) l (𝓝 c)) :
    Tendsto (fun n => deriv (fun r : ℝ => (G n).source (W n) (ω n + r • b n) (x n)) 0) l
      (𝓝 (-(3 - Δ) * c * (w * exp (-(3 - Δ) * a)))) := by
  have hf := source_limit hν hS hp hP hs hG ht hY hl hW ha
  have hc := (slope_along hν hS hp hP hs ht hY hl ha).fst_nhds
  refine ((hc.neg.mul hb).mul hf).congr fun n => ?_
  have hv : IsFreeBoundaryState betaChi (G n).ν := by rwa [hG]
  rw [(source_hasDerivAt hv (W n) (ω n) (b n) (x n)).deriv, hG]

theorem correction_limit {z : ℕ → Site} (u : ℕ → ℝ)
    (ha : Tendsto (fun n => ω n ((G n).position (z n))) l (𝓝 a))
    (hb : Tendsto (fun n => b n ((G n).position (z n))) l (𝓝 c)) :
    Tendsto (fun n => (G n).correction (u n) (z n) (ω n) - (G n).count (u n)) l (𝓝 (-Δ)) ∧
    Tendsto (fun n => deriv (fun r : ℝ => (G n).correction (u n) (z n) (ω n + r • b n)) 0)
      l (𝓝 0) := by
  have hc := slope_along hν hS hp hP hs ht hY hl ha
  constructor
  · have hv := hc.fst_nhds.sub_const 3
    change Tendsto _ _ (𝓝 (3 - Δ - 3)) at hv
    rw [show 3 - Δ - 3 = -Δ by ring] at hv
    refine hv.congr fun n => ?_
    rw [Frame.correction, hG]
    dsimp only
    ring
  · have hv := hc.snd_nhds.mul hb
    change Tendsto _ _ (𝓝 ((0 : ℝ) * c)) at hv
    rw [zero_mul] at hv
    refine hv.congr fun n => ?_
    have hν' : IsFreeBoundaryState betaChi (G n).ν := by rwa [hG]
    rw [(correction_hasDerivAt hν' (u n) (z n) (ω n) (b n)).deriv, hG]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Insertion
end
