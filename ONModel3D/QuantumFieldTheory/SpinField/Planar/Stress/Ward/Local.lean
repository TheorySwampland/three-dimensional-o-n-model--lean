module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Remainder
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Ordered

/-! Near one magnetic point the ordered comparison loses exactly one magnetic
power. All other factors are bounded uniformly on a fixed separated compact set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology

namespace WardFlux

open QFTInfra.CFT Insertion

variable {n k j : ℕ} {Δ : ℝ} {G : ScalarStressKernel 2 (Fin 2)}
  {x : Point 2} {y : Config 2 n} {i : Fin n}

theorem radius_dist (x z : Point 2) : dist x z ≤ radius (x-z) := by
  rw [dist_eq_norm]
  exact UniqueCFT.norm_le_euclidean_radius _

theorem gate_separation (ha : Apart j y) (hjk : j ≤ k)
    (hx : x ∈ tsupport (fderiv ℝ (gate k (y i)))) :
    (∀ t, width k ≤ radius (y t - x)) ∧
      ∀ t, t ≠ i → width j ≤ radius (y t - x) := by
  have hkj := width_antitone hjk
  have hy : x ∈ Metric.closedBall (y i) (2 * width j) :=
    Metric.closedBall_subset_closedBall (mul_le_mul_of_nonneg_left hkj (by norm_num))
      (gate_derivative_support k (y i) hx).1
  have he (t : Fin n) (ht : t ≠ i) : width j ≤ radius (y t - x) := by
    have h := ha.other ht.symm hy
    rw [dist_comm] at h
    exact (show width j ≤ dist (y t) x by linarith [width_pos j]).trans (radius_dist _ _)
  refine ⟨fun t => ?_, he⟩
  by_cases ht : t = i
  · subst t
    rw [← Geometry.radius_neg, neg_sub]
    exact gate_derivative_inner hx
  exact hkj.trans (he t ht)

/-- Uniform comparison on a single transition shell. The coarser index `j`
depends only on the separation of the magnetic points. -/
theorem orderedWeight_shell (hΔ : 0 < Δ) (j n : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ k, j ≤ k → ∀ y : Config 2 n, Apart j y →
      ∀ i : Fin n, ∀ x ∈ tsupport (fderiv ℝ (gate k (y i))),
        orderedWeight Δ x y ≤ A * width k ^ (-Δ) := by
  let B := width j ^ (-2*Δ)
  let C := 1 + width j ^ (-Δ) + n * B
  have hj := width_pos j
  have hB : 0 < B := Real.rpow_pos_of_pos hj _
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C^n, pow_pos hC n, fun k hjk y ha i x hx => ?_⟩
  have hk := width_pos k
  have h1 : width k ≤ 1 := by simpa [width] using width_antitone (Nat.zero_le k)
  have hpow := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hk h1 (neg_nonpos.mpr hΔ.le)
  have h1j : width j ≤ 1 := by simpa [width] using width_antitone (Nat.zero_le j)
  have hpow' := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hj h1j (neg_nonpos.mpr hΔ.le)
  obtain ⟨hxi, hxj⟩ := gate_separation ha hjk hx
  let W (t : Fin n) := 1 + radius (y t - x) ^ (-Δ) +
    ∑ s ∈ Finset.univ.filter (t < ·), radius (y t - y s) ^ (-2*Δ)
  have hsum (t : Fin n) :
      (∑ s ∈ Finset.univ.filter (t < ·), radius (y t - y s) ^ (-2*Δ)) ≤ n * B := by
    have ht (s : Fin n) (hs : s ∈ Finset.univ.filter (t < ·)) :
        radius (y t - y s) ^ (-2*Δ) ≤ B := by
      have h := ha t s (Finset.mem_filter.mp hs).2.ne
      exact Real.rpow_le_rpow_of_nonpos hj
        ((show width j ≤ dist (y t) (y s) by linarith).trans (radius_dist _ _)) (by linarith)
    refine (Finset.sum_le_sum ht).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by
      exact_mod_cast ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n))) hB.le
  have hzero (t : Fin n) : 0 ≤ W t :=
    add_nonneg (add_nonneg zero_le_one (Real.rpow_nonneg (Real.sqrt_nonneg _) _))
      (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (Real.sqrt_nonneg _) _)
  have ht (t : Fin n) (ht : t ∈ Finset.univ.erase i) : W t ≤ C :=
    add_le_add (add_le_add le_rfl (Real.rpow_le_rpow_of_nonpos hj
      (hxj t (Finset.mem_erase.mp ht).1) (neg_nonpos.mpr hΔ.le))) (hsum t)
  have hi : W i ≤ C * width k ^ (-Δ) := by
    have hm := Real.rpow_le_rpow_of_nonpos hk (hxi i) (neg_nonpos.mpr hΔ.le)
    unfold W C
    rw [add_mul, add_mul]
    exact add_le_add (add_le_add (by simpa only [one_mul] using hpow)
      (hm.trans (le_mul_of_one_le_left (by positivity) hpow')))
      ((hsum i).trans (le_mul_of_one_le_right (by positivity) hpow))
  change (∏ t, W t) ≤ _
  rw [← Fin.prod_const n C, ← Finset.mul_prod_erase _ W (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun _ => C) (Finset.mem_univ i), mul_right_comm]
  exact mul_le_mul hi (Finset.prod_le_prod₀ (fun t _ => hzero t) ht)
    (Finset.prod_nonneg fun t _ => hzero t) (by positivity)

/-- The ordered comparison for symmetric polarizations gives the raw shell
bound for every matrix unit. No symmetry of the magnetic labels is needed. -/
theorem shellBound_of_ordered (hΔ : 0 < Δ) (hg : G.IsConservedTraceless)
    (hord : ∀ (n : ℕ) (A : Tensor), A.IsSymm → ∃ C : ℝ, 0 < C ∧
      ∀ r : ℝ, 0 < r → ∀ (x : Point 2) (l : Fin n → Fin 2) (y : Config 2 n),
        Function.Injective y → (∀ i, 2 ≤ r * radius (y i - x)) →
        |G (n+1) (Fin.cons (.inr A) (.inl ∘ l)) (Fin.cons x y)| ≤
          C * r^3 * orderedWeight Δ x y) :
    HasShellBound G Δ := by
  intro m l i a b L hL hd
  obtain ⟨j, hj⟩ := (apart_eventually hL hd).exists
  obtain ⟨A, hA, ha⟩ := orderedWeight_shell hΔ j m
  let D : Tensor := Matrix.single a b 1
  obtain ⟨C, hC, hc⟩ := hord m (Splitting.symmetricPart D) (Splitting.symmetricPart_symm D)
  refine ⟨8*C*A, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop j] with k hk y hy x hx
  have hp := width_pos k
  have hxy := ((hj y hy).mono hk).distinct i hx
  have hr (t : Fin m) : 2 ≤ 2 / width k * radius (y t - x) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hp]
    exact mul_le_mul_of_nonneg_left ((gate_separation (hj y hy) hk hx).1 t) (by norm_num)
  have hbound := hc _ (by positivity) x l y (hd y hy) hr
  rw [Splitting.head_symmetric hg hxy] at hbound
  refine hbound.trans ((mul_le_mul_of_nonneg_left (ha k hk y (hj y hy) i x hx)
    (by positivity : 0 ≤ C * (2/width k)^3)).trans_eq ?_)
  rw [sub_eq_add_neg, Real.rpow_add hp, Real.rpow_neg hp.le 3,
    show width k ^ (3:ℝ) = width k ^ (3:ℕ) from by
      simpa only [Nat.cast_ofNat] using Real.rpow_natCast (width k) 3, div_pow]
  ring

end WardFlux

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
