module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Propagation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Curvature.Physical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The two physical extractions use different denominators. For a
fixed rate the mirror comparison gives a nonzero spectral mass. For
a rate tending to zero it gives the visible fraction of the amplitude
in terms of the divergence at unit radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall

open Selection.Speed Curvature Filter MeasureTheory Real Set
open scoped Topology

variable {X : Type*} [TopologicalSpace X] {b : ℝ → ℝ}

/-- Physical readings after normalization by the peak itself. The
starting radius ranges over all small fixed fractions. Neither a
positive norm nor a spectral support assertion is an input. -/
structure AtPeak (μ : ProbabilityMeasure (SpinConfiguration 2)) (T : Template b)
    (Y : ℝ → X) (F : Set X) (t₀ β ν₀ : ℝ) where
  d : ℝ
  C : ℝ
  distance : 0 ≤ d
  comparison : 0 < C
  limit : ∀ r ∈ Ioc (0 : ℝ) (1 / 4), ∀ ν ∈ Ioc 0 ν₀, ν ≤ 1 →
    ∀ (s t : ℕ → ℝ), Tendsto s atTop atTop →
      (∀ i, exponential b t₀ ν (s i) ≤ 2 * b (s i)) →
      (∀ i, error β (s i) ≤ b (s i)) →
      (∀ i, |t i - s i| ≤ 2 * (width ν : ℝ)) →
      ∀ P ∈ F, Tendsto (Y ∘ s) atTop (𝓝 P) →
      ∀ u v : ℝ, Tendsto (fun i => t i - s i) atTop (𝓝 u) →
        Tendsto (fun i => b (t i) / b (s i)) atTop (𝓝 v) →
        ∃ k : ℕ → ℕ, StrictMono k ∧ ∃ S : Radial ν,
          Resolved μ T (s ∘ k) (b ∘ (s ∘ k)) r S ∧
          exp (4 * u) * S.size (u + (d - log r)) ≤ C * v

variable {μ : ProbabilityMeasure (SpinConfiguration 2)} {T : Template b}
  {Y : ℝ → X} {F O : Set X} {m : X → ℝ} {t₀ β ν₀ γ : ℝ}

def AtPeak.propagation (h : AtPeak μ T Y F t₀ β ν₀) (D : Transfer μ) :
    Propagation Y F b t₀ β ν₀ where
  d := h.d - log (radius D T 1)
  c := 1 / (2 * factor D T)
  C := h.C
  distance := by
    obtain ⟨hr, hu⟩ := radius_mem D T one_pos
    exact sub_nonneg.mpr ((log_nonpos hr.le (by linarith only [hu])).trans h.distance)
  initial := one_div_pos.mpr (mul_pos two_pos (factor_pos D T))
  comparison := h.comparison
  limit := by
    intro ν hν hν' s t hs hh he ht P hp hY u v hu hv
    obtain ⟨k, hk, S, hS, hl⟩ :=
      h.limit _ (radius_mem D T one_pos) ν hν hν' s t hs hh he ht P hp hY u v hu hv
    have h₀ := hS.initial_lower D hν' (hs.comp hk.tendsto_atTop)
      (fun i => (error_pos _ _).trans_le (he (k i)))
    refine ⟨S.μ, S.finite, ?_, S.growth, ?_⟩
    · rw [S.initial]
      exact pow_le_pow_left₀ (one_div_pos.mpr (mul_pos two_pos (factor_pos D T))).le h₀ _
    · rw [S.shifted]
      exact pow_le_pow_left₀ (mul_nonneg (exp_pos _).le (S.nonneg _)) hl _

variable {E : Correction Y F O m b t₀} {w : Cutoff} {H : Identity E w γ}

/-- Extraction when dividing by the full amplitude, including both
endpoint errors. The gradient estimate uses the vector propagated to
unit physical radius. -/
def AtStep (μ : ProbabilityMeasure (SpinConfiguration 2)) (T : Template b)
    (H : Identity E w γ) : Prop :=
  ∀ r ∈ Ioc (0 : ℝ) (1 / 4), ∀ x : ℕ → Sample, (∀ i, Sample.Valid E (x i)) →
    Tendsto (Sample.depth ∘ x) atTop atTop → Tendsto (Sample.ν ∘ x) atTop (𝓝 0) →
    ∀ P ∈ F, Tendsto (fun i => Y (x i).j) atTop (𝓝 P) →
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∃ (S : Radial 0) (U d : ℝ) (I : ℝ → ℝ),
      9 * S.size (-log r) ^ 2 ≤ 18 * U ^ 2 ∧ Pairing I d U ∧
      (∀ t ∈ Ioc (0 : ℝ) 1, ∀ s > 0, Tendsto (fun i => H.quotient (x (k i)) t s)
        atTop (𝓝 (response I d s))) ∧
      Resolved μ T (fun i => (x (k i)).j) (fun i => Sample.size E (x (k i))) r S

/-- One small radius works on the whole class of limiting fields. -/
theorem AtStep.physical (h : AtStep μ T H) (D : Transfer μ) {θ : ℝ} (hθ : 0 < θ) :
    Physical H θ (comparison D T θ) := by
  intro x hx ht hν P hp hY
  obtain ⟨k, hk, S, U, d, I, hu, hi, hf, hr⟩ :=
    h _ (radius_mem D T hθ) x hx ht hν P hp hY
  have hj : Tendsto (fun i => ((x i).j : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun i => (hx i).depth_le) ht
  exact ⟨k, hk, U, S.size (-log (radius D T θ)), d, I, hu, hi, hf,
    hr.at_unit D hθ (hj.comp hk.tendsto_atTop) (fun i => (hx _).size_pos)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall
