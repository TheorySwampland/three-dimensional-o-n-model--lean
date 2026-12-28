module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Positive.Power
import Mathlib.Topology.Bases

/-! Passage from estimates on a single heated limit to the uniform
integer lower bound in `xy-cft/uniqueness.md` (6). -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal

open Filter
open scoped Topology

variable {β : ℝ} {T : ℕ → ℝ} {m : ℝ → ℝ}

/-- For eventually nonnegative rates, failure of a uniform lower bound
is witnessed by a single strictly increasing sequence of lengths. -/
theorem not_positive_iff (hn : ∀ᶠ n in atTop, 0 ≤ rate β T m n 1) :
    ¬ Positive β T m ↔ ∃ u : ℕ → ℕ, StrictMono u ∧
      Tendsto (fun i => rate β T m (u i) 1) atTop (𝓝 0) := by
  constructor
  · intro h
    suffices hpt : MapClusterPt 0 atTop (fun n => rate β T m n 1) from hpt.tendsto_subseq
    apply (nhds_basis_Ioo _).mapClusterPt_iff_frequently.mpr
    rintro ⟨a, b⟩ ⟨ha, hb⟩ hbad
    refine h ⟨b, hb, ?_⟩
    filter_upwards [hn, hbad] with n h₀ hnot
    exact le_of_not_gt fun hlt => hnot ⟨ha.trans_le h₀, hlt⟩
  · rintro ⟨u, hu, hz⟩ ⟨c, hc, hl⟩
    exact hc.not_ge (ge_of_tendsto hz (hu.tendsto_atTop.eventually hl))

/-- It suffices to obtain the two powers on one common covariance
sequence for each putative sequence of vanishing unit-dose rates. -/
theorem positive_of_dyadic (hn : ∀ᶠ n in atTop, 0 ≤ rate β T m n 1)
    (h : ∀ u : ℕ → ℕ, Tendsto u atTop atTop →
      Tendsto (fun i => rate β T m (u i) 1) atTop (𝓝 0) →
      ∃ cov : ℕ → ℝ, ∃ R > (0 : ℝ), ∃ c > (0 : ℝ), ∃ C > (0 : ℝ),
        ∀ᶠ j : ℕ in atTop, c * (2 ^ j * R) ^ (-(45 : ℝ) / 16) ≤ cov j ∧
          cov j ≤ C * (2 ^ j * R) ^ (-(47 : ℝ) / 16)) :
    Positive β T m := by
  by_contra hneg
  obtain ⟨u, hu, hz⟩ := (not_positive_iff hn).mp hneg
  obtain ⟨cov, R, hR, c, hc, C, _, hboth⟩ := h u hu.tendsto_atTop hz
  exact incompatible_dyadic hR hc hboth

/-- The relation `L u Q` records a heated cluster point on its realizing
sequence. It can include convergence of the critical field on that same
sequence. Neither the cluster point nor the estimates need to be uniform
in the sequence of lengths. -/
theorem positive_of_compact {X : Type*} {L : (ℕ → ℕ) → X → Prop}
    (cov : X → ℝ → ℝ → ℝ) (hn : ∀ᶠ n in atTop, 0 ≤ rate β T m n 1)
    (hcompact : ∀ u : ℕ → ℕ, Tendsto u atTop atTop →
      ∃ (k : ℕ → ℕ) (Q : X), StrictMono k ∧ L (u ∘ k) Q)
    (hlower : ∀ (u : ℕ → ℕ) (Q : X), Tendsto u atTop atTop → L u Q →
      Tendsto (fun i => rate β T m (u i) 1) atTop (𝓝 0) → DyadicLower (cov Q))
    (hupper : ∀ (u : ℕ → ℕ) (Q : X), Tendsto u atTop atTop → L u Q →
      Tendsto (fun i => rate β T m (u i) 1) atTop (𝓝 0) → DyadicUpper (cov Q)) :
    Positive β T m := by
  by_contra hneg
  obtain ⟨u, hu, hz⟩ := (not_positive_iff hn).mp hneg
  obtain ⟨k, Q, hk, hQ⟩ := hcompact u hu.tendsto_atTop
  have hv := hu.tendsto_atTop.comp hk.tendsto_atTop
  have hvz := hz.comp hk.tendsto_atTop
  exact (hlower _ Q hv hQ hvz).not_upper (hupper _ Q hv hQ hvz)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal
