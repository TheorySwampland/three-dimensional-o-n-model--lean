module

public import ONModel3D.StatisticalMechanics.Stiffness.Compact.Phase

/-! In spatial averages of the marked potential the height may be replaced by its
mean, in every finite order, continuity/macro-potential.md (4).  -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Compact

open Filter MeasureTheory
open Color (IsAligned)
open Mark (Axes)
open scoped InnerProductSpace Topology

variable {N : ℕ+} {β : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)}

theorem average_sub_mul (M R : ℕ) (f : QuantumFieldTheory.SpinField.Critical.RealTest)
    (x₀ : ℝ) (y u : Site → ℝ) : average M R f (fun x => y x * u x) - x₀ * average M R f u =
      average M R f fun x => (y x - x₀) * u x := by
  simp only [average, ← mul_div_assoc, Finset.mul_sum, ← sub_div, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun x _ => by ring

theorem ergodicReplacement (hβ : 0 < β) (hν : IsPhase β ν) (ha : IsAligned E ν)
    (hm : Moments β E ν) (he : Energy β E ν) (ht : LowerTail β E ν) :
    ErgodicReplacement β E ν := by
  intro L M q hq f hf η hη
  obtain ⟨m, C, hU⟩ := exists_rough hm he L
  have hY := meanErgodic hβ hν ha
  obtain ⟨B, hB, hfB⟩ := exists_sample_le f
  let m₂ : ℕ → ℝ := fun q => 2 ^ (2 * q) + m (2 * q)
  let T := averaged M B m₂ (2 * q - 1)
  filter_upwards [exists_replace_small hY (elliptic hβ ht) m C hf
    (by positivity : 0 < η ^ 2 / (|T| + 1)), eventually_ge_atTop 1] with R hR hR1 Q g hg
  have hrough := hU R hR1 Q g hg
  have hS : Moderate ν.toMeasure (averaged M B m₂) fun σ => average M R f fun x =>
      (lift β E x σ - ⟪E.p, magnetization ν⟫_ℝ) * bulk β E R Q g x σ :=
    average_moderate hB (hfB R) hR1 fun x =>
      (Moderate.of_bound (hY.measurable x) (.of_forall (hY.bound x))).mul (hrough.field x)
  simp only [average_sub_mul]
  have h := sum_integral_pow_le (Finset.univ : Finset Unit) (fun _ _ => hS) hq
    (by simpa using hR _ hrough)
  simp only [Finset.univ_unique, Finset.sum_singleton, Finset.card_singleton, Nat.cast_one,
    one_mul] at h
  refine h.trans (sqrt_mul_sqrt_le (by positivity) hη.le ?_)
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg η)
  linarith [le_abs_self T]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Compact
end
