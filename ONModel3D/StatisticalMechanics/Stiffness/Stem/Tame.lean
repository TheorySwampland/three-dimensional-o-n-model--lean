module

public import ONModel3D.StatisticalMechanics.Stiffness.Stem.Distance
public import ONModel3D.StatisticalMechanics.Stiffness.Color.Mean
import ONModel3D.StatisticalMechanics.Stiffness.Stem.Price
import ONModel3D.StatisticalMechanics.Stiffness.Frozen.Kernel
import ONModel3D.StatisticalMechanics.ExternalField.Kernel.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The costs of the amplitudes and the free distances in a Gibbs state. All
amplitudes are positive almost surely, and the second moment of the free
distance along an axis is at most quadratic in the length, uniformly in the
state, the axis and the site, continuity/stem.md (3). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Stem

open MeasureTheory
open Color (amplitude)
open Mark (Axes)
open scoped InnerProductSpace ENNReal

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {p : SpinSpace N}

/-- All amplitudes on an axis are positive. -/
theorem ae_inner (hβ : 0 ≤ β) (hν : IsGibbsState β ν) (hp : ‖p‖ = 1) :
    ∀ᵐ σ ∂ν.toMeasure, IsInner (amplitude p σ) := by
  let u : Spin N := ⟨p, mem_sphere_zero_iff_norm.mpr hp⟩
  have h := Frozen.ae_amplitude_pos hβ le_rfl
    (ExternalField.isFieldGibbs_zero (e := ExternalField.unit ⟨0, N.pos⟩) |>.mpr hν) u
  filter_upwards [h] with σ hσ x
  exact ⟨hσ x, (amplitude_unit hp σ x).2⟩

/-- The second moment of the cost of one amplitude. -/
theorem exists_toll_sq (hN : 2 ≤ N.val) (hβ : 0 ≤ β) : ∃ D : ℝ, 0 ≤ D ∧
    ∀ (ν : ProbabilityMeasure (SpinConfiguration N)), IsGibbsState β ν → ∀ p : SpinSpace N,
      ‖p‖ = 1 → ∀ x, ∫⁻ σ, ENNReal.ofReal (toll (amplitude p σ) x ^ 2) ∂ν.toMeasure ≤
        ENNReal.ofReal D := by
  obtain ⟨C, hC, h⟩ := exists_exponential N hβ (θ := 1/2) (by norm_num) (by norm_num)
  refine ⟨8 * Real.exp (C * (1/2)), by positivity, fun ν hν p hp x => ?_⟩
  obtain ⟨E, rfl⟩ := exists_axes hN hp
  have h1 := h ν hν E {x} (fun _ => 1/2) (fun _ => 0)
    (fun _ _ => ⟨by norm_num, le_rfl⟩) fun _ _ => ⟨le_rfl, by norm_num⟩
  simp only [Finset.sum_singleton, zero_mul, add_zero] at h1
  rw [ENNReal.ofReal_mul (by norm_num)]
  refine le_trans ?_ (mul_le_mul_right h1 _)
  rw [← lintegral_const_mul _ (((measurable_toll E.p x).const_mul _).exp.ennreal_ofReal)]
  refine lintegral_mono fun σ => ?_
  rw [← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h0 := toll_unit E.norm_p σ x
  have h2 := Real.quadratic_le_exp_of_nonneg (x := 1/2 * toll (amplitude E.p σ) x) (by positivity)
  nlinarith only [h2, h0]

theorem memLp_toll (hN : 2 ≤ N.val) (hβ : 0 ≤ β) (hν : IsGibbsState β ν) (hp : ‖p‖ = 1)
    (x : Site) : MemLp (fun σ => toll (amplitude p σ) x) 2 ν.toMeasure := by
  obtain ⟨D, -, h⟩ := exists_toll_sq (β := β) hN hβ
  have hm := measurable_toll (N := N) p x
  refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
    ⟨(hm.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun σ => sq_nonneg _)]
  exact (h ν hν p hp x).trans_lt ENNReal.ofReal_lt_top

theorem measurable_distance (β : ℝ) (p : SpinSpace N) (x y : Site) :
    Measurable fun σ : SpinConfiguration N => distance β (amplitude p σ) x y :=
  (Real.measurable_log.comp ((measurable_free β x y).comp
    (Color.continuous_amplitude p).measurable)).neg

theorem measurable_segment (p : SpinSpace N) (x : Site) (k : Fin 3) (n : ℕ) :
    Measurable fun σ : SpinConfiguration N => segment (amplitude p σ) x k n :=
  Finset.measurable_sum _ fun _ _ => measurable_toll p _

/-- The second moment of the free distance along an axis. -/
theorem exists_distance_sq (hN : 2 ≤ N.val) (hβ : 0 < β) : ∃ D : ℝ, 0 ≤ D ∧
    ∀ (ν : ProbabilityMeasure (SpinConfiguration N)), IsGibbsState β ν → ∀ p : SpinSpace N,
      ‖p‖ = 1 → ∀ (x : Site) (k : Fin 3) (n : ℕ),
        MemLp (fun σ => distance β (amplitude p σ) x (x + Pi.single k (n : ℤ))) 2 ν.toMeasure ∧
          ∫ σ, distance β (amplitude p σ) x (x + Pi.single k (n : ℤ)) ^ 2 ∂ν.toMeasure ≤
            D * (n + 1) ^ 2 := by
  obtain ⟨D, hD, h⟩ := exists_toll_sq (N := N) hN hβ.le
  have hB := bondCost_nonneg hβ
  refine ⟨2 * bondCost β ^ 2 + 8 * D, by positivity, fun ν hν p hp x k n => ?_⟩
  have ht (y : Site) := memLp_toll hN hβ.le hν hp y
  have hs : MemLp (fun σ => bondCost β * n + 2 * segment (amplitude p σ) x k n) 2 ν.toMeasure :=
    (memLp_const _).add ((memLp_finsetSum _ fun j _ => ht _).const_mul 2)
  have hle : ∀ᵐ σ ∂ν.toMeasure, distance β (amplitude p σ) x (x + Pi.single k (n : ℤ)) ∈
      Set.Icc 0 (bondCost β * n + 2 * segment (amplitude p σ) x k n) := by
    filter_upwards [ae_inner hβ.le hν hp] with σ hσ
    exact ⟨distance_nonneg hβ.le hσ.nonneg _ _, distance_line hβ hσ x k n⟩
  have hm : MemLp (fun σ => distance β (amplitude p σ) x (x + Pi.single k (n : ℤ))) 2
      ν.toMeasure := by
    refine hs.mono (measurable_distance β p _ _).aestronglyMeasurable ?_
    filter_upwards [hle] with σ hσ
    rw [Real.norm_of_nonneg hσ.1]
    exact hσ.2.trans (le_abs_self _)
  refine ⟨hm, ?_⟩
  have ht2 (y : Site) : ∫ σ, toll (amplitude p σ) y ^ 2 ∂ν.toMeasure ≤ D := by
    have h1 := h ν hν p hp y
    rw [← ofReal_integral_eq_lintegral_ofReal (ht y).integrable_sq
      (ae_of_all _ fun _ => sq_nonneg _)] at h1
    exact (ENNReal.ofReal_le_ofReal_iff hD).mp h1
  have hsum : Integrable (fun σ => ∑ j ∈ Finset.range (n + 1),
      toll (amplitude p σ) (x + Pi.single k (j : ℤ)) ^ 2) ν.toMeasure :=
    integrable_finsetSum _ fun j _ => (ht _).integrable_sq
  calc _ ≤ ∫ σ, (2 * (bondCost β * n) ^ 2 + 8 * (n + 1) * ∑ j ∈ Finset.range (n + 1),
        toll (amplitude p σ) (x + Pi.single k (j : ℤ)) ^ 2) ∂ν.toMeasure := by
        refine integral_mono_ae hm.integrable_sq ((integrable_const _).add (hsum.const_mul _)) ?_
        filter_upwards [hle] with σ hσ
        have h1 := pow_le_pow_left₀ hσ.1 hσ.2 2
        have h2 := sq_sum_le_card_mul_sum_sq (s := Finset.range (n + 1))
          (f := fun j => toll (amplitude p σ) (x + Pi.single k (j : ℤ)))
        rw [Finset.card_range] at h2
        push_cast at h2
        change _ ≤ 2 * (bondCost β * n) ^ 2 + 8 * (n + 1) * _
        change segment (amplitude p σ) x k n ^ 2 ≤ _ at h2
        nlinarith only [h1, h2, sq_nonneg (bondCost β * n - 2 * segment (amplitude p σ) x k n)]
    _ ≤ 2 * (bondCost β * n) ^ 2 + 8 * (n + 1) * ((n + 1) * D) := by
        rw [integral_add (integrable_const _) (hsum.const_mul _), integral_const, probReal_univ,
          one_smul, integral_const_mul, integral_finsetSum _ fun j _ => (ht _).integrable_sq]
        refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity))
        refine (Finset.sum_le_card_nsmul _ _ D fun j _ => ht2 _).trans_eq ?_
        rw [Finset.card_range, nsmul_eq_mul]
        push_cast
        rfl
    _ ≤ _ := by
        have h1 : bondCost β ^ 2 * (n:ℝ) ^ 2 ≤ bondCost β ^ 2 * (n + 1) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg n) (by linarith) 2)
            (sq_nonneg _)
        nlinarith only [h1]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Stem
end
