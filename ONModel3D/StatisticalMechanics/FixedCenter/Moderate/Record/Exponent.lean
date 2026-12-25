module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record.Level
public import Mathlib.Analysis.SpecificLimits.Basic

/-! The prediction errors have every exponent below `1 / 2`, with a constant which does not
depend on the torus, the law and the record. See
research/critical-state/work/moderate.md, section 三, item 5. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record

open MeasureTheory LeeYang PhaseDiagram
open QuantumFieldTheory.SpinField.Critical.Charge

variable {N : ℕ+} {A : Type} [TopologicalSpace A] [CompactSpace A] [T2Space A] [MeasurableSpace A]
  [BorelSpace A] [SecondCountableTopology A]

/-- The bound with the exponent `e`, uniformly in the regular law and in the outcome law. -/
def Uniform (N : ℕ+) (A : Type) [TopologicalSpace A] [CompactSpace A] [T2Space A]
    [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A] (C c₀ K e D : ℝ) : Prop :=
  ∀ (k : ℕ) (ν : Measure (DyadicTorus k → Spin N)) [IsProbabilityMeasure ν]
    (S : Set (Spin N → ℝ)) (ρ : Measure A) [IsProbabilityMeasure ρ] (s : A → ℝ) (r δ : ℝ),
      0 ≤ r → 0 ≤ δ → Regular ν S C r → Fair ρ s → Level ν ρ S c₀ K δ r e D

theorem exists_exponent {C c₀ K : ℝ} (hC : 0 < C) (hc0 : 0 < c₀) (hc1 : c₀ ≤ 1 / 2) (hK : 1 ≤ K)
    (n : ℕ) : ∃ e D : ℝ, 0 ≤ e ∧ e < 1 / 2 ∧ 1 / 2 - e ≤ (1 / 2) ^ (n + 1) ∧ 0 ≤ D ∧
      Uniform N A C c₀ K e D := by
  induction n with
  | zero =>
    exact ⟨0, 36, le_rfl, by norm_num, by norm_num, by norm_num,
      fun k ν _ S ρ _ s r δ hr _ hν _ => level_zero hν hr⟩
  | succ n ih =>
    obtain ⟨e, D, h0, h1, h2, h3, h4⟩ := ih
    have hq : 0 < 3 - 2 * e := by linarith
    refine ⟨1 / (3 - 2 * e), _, by positivity, ?_, ?_, ?_, fun k ν _ S ρ _ s r δ hr hδ hν hs =>
      (h4 k ν S ρ s r δ hr hδ hν hs).step hν hC hr hs hc0 hc1 hK hδ h0 h1 h3⟩
    · rw [div_lt_div_iff₀ hq two_pos]
      linarith
    · have h5 : 1 / 2 - 1 / (3 - 2 * e) = (1 / 2 - e) / (3 - 2 * e) := by
        field_simp
        ring
      rw [h5, div_le_iff₀ hq, pow_succ]
      have h6 : 0 ≤ (1 / 2 : ℝ) ^ (n + 1) := by positivity
      nlinarith
    · positivity

/-- Every exponent below `1 / 2` is reached. -/
theorem exists_uniform {C c₀ K e : ℝ} (hC : 0 < C) (hc0 : 0 < c₀) (hc1 : c₀ ≤ 1 / 2)
    (hK : 1 ≤ K) (he : e < 1 / 2) : ∃ D : ℝ, 0 ≤ D ∧ ∀ (k : ℕ)
      (ν : Measure (DyadicTorus k → Spin N)) [IsProbabilityMeasure ν] (S : Set (Spin N → ℝ))
      (ρ : Measure A) [IsProbabilityMeasure ρ] (s : A → ℝ) (r δ : ℝ), 0 ≤ r → 0 ≤ δ →
        Regular ν S C r → Fair ρ s → ∀ (ι : Type) [Fintype ι] [DecidableEq ι]
          (f : ι → A → (DyadicTorus k → Spin N) → ℝ) (u : ℝ), Kernel ρ f →
            (∀ i a ω, c₀ ≤ f i a ω) → Sparse ν ρ S f K δ u → 0 < u → u ≤ 1 → δ ≤ 2 * u → ∀ F ∈ S,
              ∑ x, gap ν ρ f Finset.univ (fun ω => F (ω x)) (∫ ω, F (ω x) ∂ν) ≤
                Fintype.card (DyadicTorus k) * (D * (u ^ e + r)) := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr he) (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨e', D, -, -, h2, h3, h4⟩ := exists_exponent (N := N) (A := A) hC hc0 hc1 hK n
  refine ⟨D, h3, fun k ν _ S ρ _ s r δ hr hδ hν hs ι _ _ f u hf hl hsp hu hu1 hδu F hF =>
    (h4 k ν S ρ s r δ hr hδ hν hs ι f u hf hl hsp hu hδu F hF).trans ?_⟩
  have h5 : (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2) ^ n :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) n.le_succ
  have h6 := Real.rpow_le_rpow_of_exponent_ge hu hu1 (by linarith : e ≤ e')
  gcongr

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record
end
