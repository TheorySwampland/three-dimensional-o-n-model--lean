module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Response.Integral
import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Response.Selection

/-! A single inverse temperature works for every test in a countable
family, uniformly over the finite sets of marked bonds. The index is the
dyadic exponent. A finite initial segment may be omitted for each test,
for example when a small lattice misses the test window. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Response

open Filter MeasureTheory Set PhaseDiagram Synchronous
open scoped ENNReal

variable {ι : Type*} [Countable ι] {a b : ℝ} {X : ι → ℕ → Reading}

/-- Endpoint conditions suffice. No regularity in temperature is required of the limiting law. -/
def Controlled (a b : ℝ) (X : ℕ → Reading) : Prop :=
  ∃ C : ℝ, ∀ᶠ n in atTop, IsTest (X n) ∧ 0 < mean (X n) a ∧
    Real.log (mean (X n) b / mean (X n) a) ≤ C * (n + 1 : ℝ)

theorem ae_total_lt (ha : 0 ≤ a) (hab : a ≤ b) (hX : ∀ i, Controlled a b (X i)) :
    ∀ᵐ β ∂volume.restrict (Ioo a b), ∀ i, ∀ᶠ n in atTop,
      total (X i n) β < ENNReal.ofReal ((n + 1 : ℝ) ^ 3) := by
  rw [restrict_Ioo_eq_restrict_Ioc]
  have he (i : ι) : ∃ (C : ℝ) (N : ℕ), ∀ n ≥ N, IsTest (X i n) ∧ 0 < mean (X i n) a ∧
      Real.log (mean (X i n) b / mean (X i n) a) ≤ C * (n + 1 : ℝ) := by
    obtain ⟨C, h⟩ := hX i
    exact ⟨C, eventually_atTop.1 h⟩
  choose C N h using he
  let G (i : ι) (n : ℕ) := if N i ≤ n then total (X i n) else (0 : ℝ → ℝ≥0∞)
  have hm (i : ι) (n : ℕ) : AEMeasurable (G i n) (volume.restrict (Ioc a b)) := by
    unfold G
    split
    · next hn => exact (integral_total_le (h i n hn).1 ha hab (h i n hn).2.1).1
    · exact aemeasurable_const
  have hu (i : ι) : ∃ c : ℝ, ∀ n : ℕ, (∫⁻ x in Ioc a b, G i n x) ≤
      ENNReal.ofReal (c * (n + 1 : ℝ)) := by
    refine ⟨C i, fun n => ?_⟩
    by_cases hn : N i ≤ n
    · rw [show G i n = total (X i n) from ite_eq_left hn]
      exact (integral_total_le (h i n hn).1 ha hab (h i n hn).2.1).2.trans
        (ENNReal.ofReal_le_ofReal (h i n hn).2.2)
    · simp [G, hn]
  filter_upwards [ae_cubic hm hu] with β hβ i
  filter_upwards [hβ i, eventually_ge_atTop (N i)] with n hn hN
  simpa only [G, ite_eq_left hN] using hn

theorem ae_rate_le (ha : 0 ≤ a) (hab : a ≤ b) (hX : ∀ i, Controlled a b (X i)) :
    ∀ᵐ β ∂volume.restrict (Ioo a b), ∀ i, ∀ᶠ n in atTop, ∀ B : Finset LatticeBond,
      rate (X i n) β B ≤ (n + 1 : ℝ) ^ 3 := by
  filter_upwards [ae_total_lt ha hab hX, ae_restrict_mem measurableSet_Ioo] with β hβ hβ' i
  obtain ⟨_, h⟩ := hX i
  filter_upwards [hβ i, h] with n hn htest B
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    ((ofReal_rate_le_total htest.1 ha htest.2.1 hβ'.1.le B).trans hn.le)

theorem exists_rate_le (ha : 0 ≤ a) (hab : a < b) (hX : ∀ i, Controlled a b (X i)) :
    ∃ β ∈ Ioo a b, ∀ i, ∀ᶠ n in atTop, ∀ B : Finset LatticeBond,
      rate (X i n) β B ≤ (n + 1 : ℝ) ^ 3 := by
  have : (ae (volume.restrict (Ioo a b))).NeBot := ae_neBot.mpr (by
    intro h
    have hm := Measure.restrict_apply_univ (μ := volume) (Ioo a b)
    rw [h, FunLike.coe_zero, Pi.zero_apply, Real.volume_Ioo] at hm
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne hm)
  exact ((ae_restrict_mem measurableSet_Ioo).and (ae_rate_le ha hab.le hX)).exists

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Response
