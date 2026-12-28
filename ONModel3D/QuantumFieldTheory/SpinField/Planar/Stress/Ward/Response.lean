module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Window

/-! The magnetic response of two windows in a common cell is bounded by a constant
times the fifth power of the radius corrected by the two magnetic dimensions. The
derivative can cost one inverse power in at most one of the two shrinking slots. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology

open Critical.Interaction
open Function (update update_comm update_self update_idem update_of_ne)

variable {μ : FieldLaw 2} {K : Kernel 2} {Δ : ℝ} {n : ℕ} {i j : Fin n}

/-- A single uniform constant controls the rescaled action on all cells. -/
theorem wardTest_bound (Δ : ℝ) (v : Fin 3 → RealTest) :
    ∃ D : ℝ, 0 < D ∧ ∀ (d M : ℝ), 0 < d → d ≤ 1 → 0 ≤ M →
      ∀ (x : Point 2) (g : SpinTest 2), WardCell d M x g →
      ∀ y, ‖wardTest Δ v g y‖ ≤ D * (M/d) := by
  let s (f : RealTest) := SchwartzMap.seminorm ℝ 0 0 f
  let a := ‖Δ/3-1‖ * s (wardDivergence v)
  have hs (f : RealTest) : 0 ≤ s f := apply_nonneg _ _
  have ha : 0 ≤ a := mul_nonneg (norm_nonneg _) (hs _)
  refine ⟨a + ∑ i, (s (v i) + 1), ?_, ?_⟩
  · exact add_pos_of_nonneg_of_pos ha (Finset.sum_pos (fun i _ =>
      add_pos_of_nonneg_of_pos (hs (v i)) one_pos) Finset.univ_nonempty)
  intro d M hd hd' hM x g hg y
  have hdM : M ≤ M/d := (le_div_iff₀ hd).mpr (mul_le_of_le_one_right hM hd')
  rw [wardTest_apply, trace_strain, ← ward_directional, add_mul, Finset.sum_mul]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, norm_mul]
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left ((wardDivergence v).norm_le_seminorm ℝ y) (norm_nonneg _))
      ((hg.value y).trans hdM) (norm_nonneg _) ha
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_smul, ← wardPartial_apply]
    exact mul_le_mul (((v k).norm_le_seminorm ℝ y).trans (le_add_of_nonneg_right zero_le_one))
      (hg.slope k y) (norm_nonneg _) (add_nonneg (hs _) zero_le_one)

private theorem lower_power {d : ℝ} (hd : 0 < d) (Δ : ℝ) :
    d^(6-2*Δ) = d^(5-2*Δ) * d := by
  rw [show 6 - 2*Δ = (5 - 2*Δ) + 1 by ring, Real.rpow_add hd, Real.rpow_one]

private theorem slot_bound (hm : WardMoments μ) (hk : RepresentsCompactMoments μ K)
    (hc : ConformalLaw μ Δ) (v : Fin 3 → RealTest) (f : Fin n → SpinTest 2)
    (hij : i ≠ j) (k : Fin n) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d M : ℝ), 0 < d → d ≤ 1 → 0 ≤ M →
      ∀ (x : Point 2) (g h : SpinTest 2), WardCell d M x g → WardCell d M x h →
        let u := update (update f i g) j h
        |mixedMoment μ (update u k (wardTest Δ v (u k)))| ≤ C * d^(5-2*Δ) * M^2 := by
  obtain ⟨D, hD, hder⟩ := wardTest_bound Δ v
  obtain ⟨A, hA, ha⟩ := hm.cell_pair hk hc f hij
  by_cases hki : k = i
  · subst k
    refine ⟨A * D, mul_pos hA hD, fun d M hd hd' hM x g h hg hh => ?_⟩
    dsimp only
    rw [update_of_ne hij, update_self, update_comm hij.symm, update_idem]
    refine (ha d (D * (M/d)) M hd (by positivity) hM x _ _
      (hder d M hd hd' hM x g hg) hh.value
      ((wardTest_tsupport_subset _ _ _).trans hg.support) hh.support).trans_eq ?_
    rw [lower_power hd]
    field_simp
  by_cases hkj : k = j
  · subst k
    refine ⟨A * D, mul_pos hA hD, fun d M hd hd' hM x g h hg hh => ?_⟩
    dsimp only
    rw [update_self, update_idem]
    refine (ha d M (D * (M/d)) hd hM (by positivity) x _ _
      hg.value (hder d M hd hd' hM x h hh)
      hg.support ((wardTest_tsupport_subset _ _ _).trans hh.support)).trans_eq ?_
    rw [lower_power hd]
    field_simp
  obtain ⟨C, hC, ht⟩ := hm.cell_pair hk hc (update f k (wardTest Δ v (f k))) hij
  refine ⟨C, hC, fun d M hd hd' hM x g h hg hh => ?_⟩
  dsimp only
  rw [update_of_ne hkj, update_of_ne hki, update_comm (Ne.symm hkj),
    update_comm (Ne.symm hki)]
  refine (ht d M M hd hM hM x g h hg.value hh.value hg.support hh.support).trans ?_
  rw [lower_power hd, mul_assoc _ M M, ← sq, ← mul_assoc C]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) hd') (sq_nonneg _)

/-- Two shrinking magnetic windows, with all other tests on their original scales. -/
theorem WardMoments.response_bound (hm : WardMoments μ) (hk : RepresentsCompactMoments μ K)
    (hc : ConformalLaw μ Δ) (v : Fin 3 → RealTest) (f : Fin n → SpinTest 2)
    (hij : i ≠ j) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d M : ℝ), 0 < d → d ≤ 1 → 0 ≤ M →
      ∀ (x : Point 2) (g h : SpinTest 2), WardCell d M x g → WardCell d M x h →
        |wardResponse μ Δ v (update (update f i g) j h)| ≤ C * d^(5-2*Δ) * M^2 := by
  choose C hC ht using slot_bound hm hk hc v f hij
  refine ⟨∑ k, C k, Finset.sum_pos (fun k _ => hC k) ⟨i, Finset.mem_univ _⟩,
    fun d M hd hd' hM x g h hg hh => ?_⟩
  rw [wardResponse, Finset.sum_mul, Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum
    fun k _ => ht k d M hd hd' hM x g h hg hh)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
