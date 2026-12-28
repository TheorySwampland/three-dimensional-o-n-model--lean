module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Fixed
public import Mathlib.Dynamics.BirkhoffSum.Basic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Return.Invariant
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction

/-! A continuous additive reading which is strictly negative on fixed
fields has a common time at which it is negative on the entire compact
cluster set. The sampling time is the step in the axis criterion. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Evolution

open Filter MeasureTheory Set
open scoped BoundedContinuousFunction

variable {X : Type} [TopologicalSpace X] [T2Space X] {K : Set X} {S : ℝ → X → X}
  {m δ D : X → ℝ} {r : ℝ}

theorem sum_negative (h : Evolution K S m δ) (hk : IsCompact K)
    (a : Axis K S δ D r) {g : X → ℝ} (hg : ContinuousOn g K)
    {b : ℝ} (hb : b < 0) (hf : ∀ P ∈ fixed K S, g P ≤ b) :
    ∃ n : ℕ, ∀ P : K, birkhoffSum (h.restrict r) (K.domRestrict g) (n + 1) P < 0 := by
  let : MeasurableSpace ↥K := borel ↥K
  let : BorelSpace ↥K := ⟨rfl⟩
  have : CompactSpace ↥K := isCompact_iff_compactSpace.mp hk
  let G : K →ᵇ ℝ := .mkOfCompact ⟨_, continuousOn_iff_continuous_domRestrict.mp hg⟩
  by_contra! hn
  have hu (n : ℕ) : ∃ P, 0 ≤ birkhoffAverage ℝ (h.restrict r) G (n + 1) P := by
    obtain ⟨P, hP⟩ := hn n
    exact ⟨P, mul_nonneg (by positivity : 0 ≤ (↑(n + 1) : ℝ)⁻¹) hP⟩
  obtain ⟨ρ, hp, hρ, hl⟩ :=
    IntegerCharge.Growth.Return.invariant (h.continuous_restrict r) hu
  have he : ∀ᵐ P ∂ρ, G P ≤ b := (h.ae_fixed a hρ).mono fun P hP => hf P.val hP
  have ht := integral_mono_ae (G.integrable ρ) (integrable_const b) he
  rw [integral_const, probReal_univ, one_smul] at ht
  exact hb.not_ge (hl.trans ht)

theorem common_negative (h : Evolution K S m δ) (hk : IsCompact K)
    (a : Axis K S δ D r) {g : ℝ → X → ℝ} (hg : ContinuousOn (g r) K)
    (hadd : ∀ P ∈ K, ∀ t u, g (t + u) P = g t P + g u (S t P))
    {b : ℝ} (hb : b < 0) (hf : ∀ P ∈ fixed K S, g r P ≤ b) :
    ∃ T : ℝ, 0 < T ∧ ∀ P ∈ K, g T P < 0 := by
  have hs (n : ℕ) (P : K) :
      birkhoffSum (h.restrict r) (K.domRestrict (g r)) (n + 1) P = g ((n + 1 : ℝ) * r) P := by
    induction n generalizing P with
    | zero => simp
    | succ n ih =>
      rw [birkhoffSum_succ_apply', ih, Nat.cast_succ,
        show ((n : ℝ) + 1 + 1) * r = r + (n + 1) * r by ring, hadd _ P.property]
      rfl
  obtain ⟨n, hn⟩ := h.sum_negative hk a hg hb hf
  refine ⟨(n + 1 : ℝ) * r, mul_pos (by positivity) a.pos, fun P hP => ?_⟩
  exact (hs n ⟨P, hP⟩) ▸ hn ⟨P, hP⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Evolution
