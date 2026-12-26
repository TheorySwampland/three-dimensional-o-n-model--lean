module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Lifted.Score

/-! A one-step path has the snapshot law, including the tilt. Its
first and second moments are controlled by the same projection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Lifted

open Finset MeasureTheory PhaseDiagram Four.Stream
open scoped ComplexConjugate

variable {N : ℕ+} {V E : Type} {m : ℕ} {s Δ B : ℝ}

theorem time_one (s : ℝ) : Polar.time s (0 : Fin 1) = s := by simp [Polar.time]

variable (G : Graph N V E)

theorem evaluate_one (s : ℝ) (ω : World N V E 1) :
    Convert.evaluate 0 (G.path s ω) = G.scatter s (now ω 1) := by
  rw [Convert.evaluate_path, time_one]
  rfl

theorem path_one (s : ℝ) (ω : World N V E 1) :
    G.path s ω = Film.still (G.scatter s (now ω 1)) := by
  rw [← evaluate_one]
  refine Prod.ext rfl ?_
  funext i j
  rw [Subsingleton.elim j 0]
  rfl

variable [Fintype V] [Fintype E]

theorem now_one (hs : 0 < s) :
    MeasurePreserving (fun ω => now ω 1) (G.law 1 s) (G.snap s) := by
  have h := Convert.now_preserving G hs (0 : Fin 1)
  rw [time_one] at h
  exact h

theorem integral_one (hs : 0 < s) {f : Snapshot N V E → ℂ} (hf : Measurable f) :
    (∫ ω, f (now ω 1) ∂G.law 1 s) = ∫ x, f x ∂G.snap s := by
  have h := now_one G hs
  rw [← h.map_eq, integral_map h.measurable.aemeasurable hf.aestronglyMeasurable]

variable (t : E → ℝ)

omit [Fintype V] in
theorem boost_one (s : ℝ) (ω : World N V E 1) :
    G.boost t (G.path s ω) = Endpoint.sceneBoost G t (G.scatter s (now ω 1)) := by
  rw [path_one, Film.boost_still]
  rfl

theorem ratio_single (hs : 0 < s) (ω : World N V E 1) :
    G.ratio s t (G.path s ω) = Real.exp (G.gain t s (now ω 1)) := by
  rw [path_one, exp_gain G t hs]

theorem integrable_boost_one (hs : 0 < s)
    (hi : Integrable (fun x => Endpoint.sceneBoost G t (G.scatter s x)) (G.snap s)) :
    Integrable (fun ω => G.boost t (G.path s ω)) (G.law 1 s) := by
  simp_rw [boost_one]
  exact (now_one G hs).integrable_comp_of_integrable hi

theorem integrable_gain (hs : 0 < s)
    (hi : Integrable (fun x => Endpoint.sceneBoost G t (G.scatter s x)) (G.snap s)) :
    Integrable (fun x => Real.exp (G.gain t s x)) (G.snap s) := by
  have h := integrable_ratio G t hs (integrable_boost_one G t hs hi)
  simp_rw [ratio_single G t hs] at h
  exact ((now_one G hs).integrable_comp (measurable_gain G t hs).exp.aestronglyMeasurable).mp h

theorem integrable_gain_sq (hs : 0 < s)
    (hi : Integrable (fun x => Endpoint.sceneBoost G (fun e => 2*t e) (G.scatter s x))
      (G.snap s)) :
    Integrable (fun x => Real.exp (G.gain t s x) ^ 2) (G.snap s) := by
  refine (integrable_gain G _ hs hi).mono'
    ((measurable_gain G t hs).exp.pow_const (2 : ℕ)).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact exp_gain_sq G t hs _

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Lifted
end
