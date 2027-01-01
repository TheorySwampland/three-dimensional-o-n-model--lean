module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Representation.Variation.Moving
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The optical central difference and the affine derivative vary continuously in a smooth bounded family on a noncolliding set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Representation.Variation

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame CompactSource PositiveSource Rate cut cut_mem cut_zero cut_one)
open Critical NonGaussian Stress.Fixed
open Source.Insertion (cov cum)
open scoped Topology ContDiff

open Motion (SmoothTest)
open Optics (intensity window Whole)
open Surface (delta delta_zero)
variable {u : Ultrafilter ℕ} {F : ℕ → Frame} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {a x l q c : ℕ → ℝ} {C d κ : ℝ} {φ : ℝ → ℝ}
    {L D g : Point 2 → ℝ} {y : Point 2} {w : ℕ → Site}

variable (h : Cloud.Route u F ν a q x l C φ)
    (A : Mixed.Table u ν (Cloud.time F) (Reference.reading F a))
    (hρ : ∀ i, (F i).ρ = l i^2)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {K : Set X}
    {Y : X → Point 2} {V : X → Point 2 → ℝ} {R : ℝ}

include h hρ

theorem slope_continuous (hp : Whole (intensity d L)) (hl : ContDiff ℝ 1 L)
    (hy : ContinuousOn Y K) (hn : ∀ s ∈ K, Y s ≠ 0)
    (hv : ContDiff ℝ 1 (Function.uncurry V)) (hb : ∀ s ∈ K, ∀ q, |V s q| ≤ R) :
    ContinuousOn (fun s => slope (Optics.result A φ d) L (V s) (Y s)) K := by
  have h₁ := change_continuous h A hρ hp hl hy hn hv hb
  have he (U : X → Point 2 → ℝ) (hu : Continuous (Function.uncurry U)) :
      ContinuousOn (fun s => Cloud.compactPair A φ (intensity d L) (U s) 0 (Y s)) K := by
    obtain ⟨B,hB,hf⟩ := hp
    have hi : ContDiff ℝ 1 (intensity d L) := (contDiff_const.mul hl).exp
    refine Surface.continuous_chart h A hρ (p := fun _ => intensity d L)
      (hi.comp contDiff_snd) hu hy hn ?_
    intro s _
    exact ⟨B,hB,.of_forall fun _ q => ⟨(exp_pos _).le,
      (le_abs_self _).trans (hf.bound _)⟩⟩
  have h₂ := he (fun s => L+V s) ((hl.continuous.comp continuous_snd).add hv.continuous)
  have h₃ := he (fun s => L-V s) ((hl.continuous.comp continuous_snd).sub hv.continuous)
  refine (h₁.add ((h₂.sub h₃).div_const 2)).congr (fun s hs => ?_)
  have hd : ContDiff ℝ 1 (V s) := hv.comp (contDiff_const.prodMk contDiff_id)
  exact (Surface.derivative h A hρ hp hl (hn s hs) hd (hb s hs)).deriv

theorem bound (hp : Whole (intensity d L)) (hl : ContDiff ℝ 1 L)
    (hd : SmoothTest D) (B : ℝ) :
    ∃ M ≥ (0:ℝ), ∀ y : Point 2, ‖y‖ ∈ Icc 20000000 B →
      |slope (Optics.result A φ d) L D y| ≤ M := by
  let S := {y : Point 2 | ‖y‖ ∈ Icc 20000000 B}
  have hc : IsCompact S := (isCompact_closedBall 0 B).of_isClosed_subset
    (isClosed_Icc.preimage continuous_norm) fun y hy => by
      rw [Metric.mem_closedBall,dist_zero_right]
      exact hy.2
  obtain ⟨D₀,hD⟩ := hd.2
  have he := slope_continuous h A hρ (Y := id) (K := S) (V := fun _ => D) hp hl continuousOn_id
    (fun y hy => norm_pos_iff.mp (by change 0 < ‖y‖; linarith only [show 20000000 ≤ ‖y‖ from hy.1]))
    ((hd.1.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).comp contDiff_snd) (fun _ _ => hD)
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuousOn he
  exact ⟨|M|,abs_nonneg _,fun y hy => by
    rw [← Real.norm_eq_abs]
    exact (hM y hy).trans (le_abs_self M)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Representation.Variation
end
