module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Band
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Passage from radial propagation at a fixed field to a uniform peak
width on actual visits. The constant is fixed before choosing the rate,
whereas the neighborhood and late threshold may depend on the rate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak

open Selection.Speed Filter Real MeasureTheory Set
open scoped Topology

variable {X : Type*} [TopologicalSpace X]

/-- Physical input on a normalized sequence of true peaks. The measure
is that of the divergence at the starting sphere. Its growth constant
can depend on the limit, the rate, and the chosen sequence. -/
structure Propagation (Y : ℝ → X) (F : Set X) (b : ℝ → ℝ) (t₀ β ν₀ : ℝ) where
  d : ℝ
  c : ℝ
  C : ℝ
  distance : 0 ≤ d
  initial : 0 < c
  comparison : 0 < C
  limit : ∀ ν ∈ Ioc 0 ν₀, ν ≤ 1 →
    ∀ (s t : ℕ → ℝ), Tendsto s atTop atTop →
      (∀ i, exponential b t₀ ν (s i) ≤ 2 * b (s i)) →
      (∀ i, error β (s i) ≤ b (s i)) →
      (∀ i, |t i - s i| ≤ 2 * (width ν : ℝ)) →
      ∀ P ∈ F, Tendsto (Y ∘ s) atTop (𝓝 P) →
      ∀ u r : ℝ, Tendsto (fun i => t i - s i) atTop (𝓝 u) →
        Tendsto (fun i => b (t i) / b (s i)) atTop (𝓝 r) →
        ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ c ^ 2 ≤ μ.real univ ∧
          Growth μ ν ∧ propagated μ d u ≤ (C * r) ^ 2

variable {Y : ℝ → X} {F K : Set X} {b : ℝ → ℝ} {t₀ β ν₀ ν : ℝ}

namespace Propagation

def gain (h : Propagation Y F b t₀ β ν₀) : ℝ :=
  h.c * exp (-4 - 5 * h.d) / (2 * h.C)

theorem gain_pos (h : Propagation Y F b t₀ β ν₀) : 0 < h.gain :=
  div_pos (mul_pos h.initial (exp_pos _)) (mul_pos two_pos h.comparison)

private theorem ratio (h : Propagation Y F b t₀ β ν₀) (hν : ν ∈ Ioc 0 ν₀)
    (hν' : ν ≤ 1) (s t : ℕ → ℝ) (hs : Tendsto s atTop atTop)
    (hh : ∀ i, exponential b t₀ ν (s i) ≤ 2 * b (s i))
    (he : ∀ i, error β (s i) ≤ b (s i))
    (ht : ∀ i, |t i - s i| ≤ 2 * (width ν : ℝ))
    (hb : ∀ i, 0 ≤ b (t i)) {P : X} (hP : P ∈ F) (hY : Tendsto (Y ∘ s) atTop (𝓝 P)) :
    ∃ i, h.gain * b (s i) ≤ b (t i) := by
  by_contra! hn
  let W := 2 * (width ν : ℝ)
  let f (i : ℕ) := (t i - s i, b (t i) / b (s i))
  have hf (i : ℕ) : f i ∈ Icc (-W) W ×ˢ Icc 0 h.gain := by
    have hp := (error_pos _ _).trans_le (he i)
    exact ⟨abs_le.mp (ht i), div_nonneg (hb i) hp.le, ((div_lt_iff₀ hp).mpr (hn i)).le⟩
  obtain ⟨⟨u, r⟩, hu, k, hk, hlim⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq hf
  have hk' := hk.tendsto_atTop
  obtain ⟨μ, hμ, hm, hg, hv⟩ := h.limit ν hν hν' (s ∘ k) (t ∘ k) (hs.comp hk')
    (fun i => hh (k i)) (fun i => he (k i)) (fun i => ht (k i)) P hP (hY.comp hk')
    u r ((continuous_fst.tendsto _).comp hlim) ((continuous_snd.tendsto _).comp hlim)
  have hsq : (h.c * exp (-4 - 5 * h.d)) ^ 2 ≤ (h.C * r) ^ 2 := by
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_right hm (sq_nonneg _)).trans
      ((hg.lower hν.1 hν' h.distance (abs_le.mpr hu.1)).trans hv)
  have hle := le_of_sq_le_sq hsq (mul_nonneg h.comparison.le hu.2.1)
  have hr := (le_div_iff₀ (mul_pos two_pos h.comparison)).mp hu.2.2
  linarith only [hle, hr, mul_pos h.initial (exp_pos (-4 - 5 * h.d))]

/-- The same positive fraction works for all sufficiently small fixed
rates. No sequential hypothesis with a moving rate was used here. -/
theorem uniform (h : Propagation Y F b t₀ β ν₀) (d : Gauge F) (hc : Trajectory Y K)
    (hb : ∀ s ≥ t₀, 0 ≤ b s) (hν : ν ∈ Ioc 0 ν₀) (hν' : ν ≤ 1) :
    ∃ U : Set X, IsOpen U ∧ F ⊆ U ∧ ∃ T : ℝ, ∀ (L R : ℝ), T ≤ L →
      (∀ s ∈ Icc L R, Y s ∈ U) → Width b t₀ β ν L R h.gain := by
  let valid (z : ℝ × ℝ) := exponential b t₀ ν z.1 ≤ 2 * b z.1 ∧
    error β z.1 ≤ b z.1 ∧ |z.2 - z.1| ≤ 2 * (width ν : ℝ) ∧ t₀ ≤ z.2
  let good (z : ℝ × ℝ) := h.gain * b z.1 ≤ b z.2
  have hp := d.uniform hc Prod.fst Prod.fst (fun _ => 0) valid good
    (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun z hz hs _ _ hP hY =>
      h.ratio hν hν' (Prod.fst ∘ z) (Prod.snd ∘ z) hs (fun i => (hz i).1)
        (fun i => (hz i).2.1) (fun i => (hz i).2.2.1) (fun i => hb _ (hz i).2.2.2) hP hY)
  obtain ⟨U, hU, hF, T, ε, hε, hgood⟩ := hp
  refine ⟨U, hU, hF, max T (t₀ + 2 * width ν), ?_⟩
  intro L R hL hO s hs hh he t ht
  have hl := (max_le_iff.mp hL).2.trans hs.1
  change |t - s| ≤ 2 * (width ν : ℝ) at ht
  exact hgood (s, t) ⟨hh, he, ht, by change t₀ ≤ t; linarith only [hl, (abs_le.mp ht).1]⟩
    ((max_le_iff.mp hL).1.trans hs.1) hε.le (hO s hs)

end Propagation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak
