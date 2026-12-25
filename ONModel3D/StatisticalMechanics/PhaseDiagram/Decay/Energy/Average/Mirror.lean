module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy.Average.Limit

/-! The limit kernel of summable/laplacian.md inherits the cubic symmetries and
the reflection positivity off the mirrors. The sources are rounded away from
the mirror, which keeps them at distance one on every scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy

open Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

variable {D : Site → ℝ} {P : ℕ → ℕ → ℝ} {U : Ultrafilter ℕ} {K : ℝ}

theorem Slow.ratio_sum {E : ℕ → ℝ} (h : Slow E P) (n : ℕ) {J : Type} [Fintype J] (c : J → ℝ)
    {a : J → ℕ → ℝ} (ha : ∀ j, ∃ M, ∀ i, |a j i| ≤ M) :
    ratio E (P n) (fun i => ∑ j, c j * a j i) = ∑ j, c j * ratio E (P n) (a j) := by
  simp only [← ratio_mul_left]
  unfold ratio
  rw [← Finset.sum_div, ← Summable.tsum_finsetSum]
  · simp only [Finset.mul_sum]
  · intro j _
    obtain ⟨M,hM⟩ := ha j
    refine h.summable_mul n (C := |c j| * M) fun i => ?_
    rw [abs_mul]
    gcongr
    exact hM i

/-- A form which is nonnegative on roundings is nonnegative in the limit. -/
theorem blow_form (h : Decaying D) (hP : Slow (energy D) P) (hU : (U : Filter ℕ) ≤ atTop)
    {J : Type} [Fintype J] (c : J → ℝ) (x : J → Point 2) (q : J → ℝ → Site)
    (hx : ∀ j, x j ≠ 0) (hq : ∀ j, Near K (x j) (q j))
    (hpos : ∀ t : ℝ, 0 < t → 0 ≤ ∑ j, c j * D (q j t)) :
    0 ≤ ∑ j, c j * blow D P U (x j) := by
  have h1 := tendsto_finsetSum Finset.univ fun j _ =>
    (tendsto_blow h hP hU (hx j) (hq j)).const_mul (c j)
  refine ge_of_tendsto' h1 fun n => ?_
  rw [← hP.ratio_sum n c fun j => h.layer_bounded (hx j) (hq j)]
  refine div_nonneg (tsum_nonneg fun i => mul_nonneg (hP.nonneg n i) ?_) (hP.pos n).le
  have h2 : ∑ j, c j * layer D (q j) i =
      ∫ t in (2:ℝ)^i..2^(i+1), ∑ j, c j * (t^4 * D (q j t)) := by
    rw [intervalIntegral.integral_finsetSum fun j _ =>
      (h.integrable (hq j).measurable _ _).const_mul (c j)]
    simp only [intervalIntegral.integral_const_mul, layer]
  change 0 ≤ ∑ j, c j * layer D (q j) i
  rw [h2]
  refine intervalIntegral.integral_nonneg (pow_le_pow_right₀ (by norm_num) (by omega)) fun t ht => ?_
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht.1
  have h3 : ∑ j, c j * (t^4 * D (q j t)) = t^4 * ∑ j, c j * D (q j t) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h3]
  exact mul_nonneg (by positivity) (hpos t ht0)

theorem blow_perm (hr : Reflective 1 D) (e : Equiv.Perm (Fin 3)) (x : Point 2) :
    blow D P U (x ∘ e) = blow D P U x := by
  have : layer D (ray (x ∘ e)) = layer D (ray x) := by
    funext i
    unfold layer
    congr 1
    funext t
    rw [← hr.perm e (ray x t)]
    rfl
  simp only [blow, blend, this]

theorem blow_flip (h : Decaying D) (hP : Slow (energy D) P) (hU : (U : Filter ℕ) ≤ atTop)
    (hr : Reflective 1 D) (k : Fin 3) (x : Point 2) :
    blow D P U (Function.update x k (-x k)) = blow D P U x := by
  by_cases hx : x = 0
  · subst hx; simp
  have hx' : Function.update x k (-x k) ≠ 0 := by
    intro h0
    refine hx (funext fun m => ?_)
    have := congrFun h0 m
    rcases eq_or_ne m k with rfl | hm
    · simpa using this
    · simpa [hm] using this
  have hn := near_ray (Function.update x k (-x k))
  have hq : Near 1 x fun t => Function.update (ray (Function.update x k (-x k)) t) k
      (-ray (Function.update x k (-x k)) t k) := by
    refine ⟨(measurable_of_countable fun y : Site => Function.update y k (-y k)).comp hn.measurable,
      fun t ht m => ?_⟩
    have := hn.close t ht m
    rcases eq_or_ne m k with rfl | hm
    · rw [Function.update_self] at this ⊢
      rw [← abs_neg]
      push_cast
      convert this using 2
      ring
    · rw [Function.update_of_ne hm] at this ⊢
      exact this
  refine tendsto_nhds_unique (tendsto_blow h hP hU hx' hn) ?_
  convert tendsto_blow h hP hU hx hq using 3
  funext i
  simp only [layer, hr.flip]

theorem abs_floor_add (s u : ℝ) : |((⌊s⌋ + 1 + (⌊u⌋ + 1) : ℤ) : ℝ) - (s + u)| ≤ 2 := by
  push_cast
  rw [abs_le]
  constructor <;> linarith [Int.floor_le s, Int.lt_floor_add_one s, Int.floor_le u,
    Int.lt_floor_add_one u]

theorem abs_floor_sub (s u : ℝ) : |((⌊s⌋ - ⌊u⌋ : ℤ) : ℝ) - (s - u)| ≤ 2 := by
  push_cast
  rw [abs_le]
  constructor <;> linarith [Int.floor_le s, Int.lt_floor_add_one s, Int.floor_le u,
    Int.lt_floor_add_one u]

theorem blow_axis (h : Decaying D) (hP : Slow (energy D) P) (hU : (U : Filter ℕ) ≤ atTop)
    (hr : Reflective 1 D) (I : Type) [Fintype I] (x : I → Point 2) (c : I → ℝ)
    (hx : ∀ s, 0 < x s 0) : 0 ≤ ∑ s, ∑ t, c s * c t *
      blow D P U ![x s 0 + x t 0, x s 1 - x t 1, x s 2 - x t 2] := by
  have hf k (y : Point 2) : Measurable fun u : ℝ => ⌊u * y k⌋ :=
    (measurable_id.mul_const _).floor
  have := blow_form (K := 2) h hP hU (J := I × I) (fun j => c j.1 * c j.2)
    (fun j => ![x j.1 0 + x j.2 0, x j.1 1 - x j.2 1, x j.1 2 - x j.2 2])
    (fun j u => ![⌊u * x j.1 0⌋ + 1 + (⌊u * x j.2 0⌋ + 1), ⌊u * x j.1 1⌋ - ⌊u * x j.2 1⌋,
      ⌊u * x j.1 2⌋ - ⌊u * x j.2 2⌋])
    (fun j h0 => by
      have := congrFun h0 0
      simp only [Matrix.cons_val_zero, Pi.zero_apply] at this
      linarith [hx j.1, hx j.2])
    (fun j => ⟨Measurable.of_eval fun k => by
        fin_cases k
        · exact ((hf _ _).add_const 1).add ((hf _ _).add_const 1)
        · exact (hf _ _).sub (hf _ _)
        · exact (hf _ _).sub (hf _ _), fun u _ k => by
        fin_cases k
        · simpa [mul_add] using abs_floor_add (u * x j.1 0) (u * x j.2 0)
        · simpa [mul_sub] using abs_floor_sub (u * x j.1 1) (u * x j.2 1)
        · simpa [mul_sub] using abs_floor_sub (u * x j.1 2) (u * x j.2 2)⟩)
    fun u hu => by
      have := hr.axis I (fun s => ![⌊u * x s 0⌋ + 1, ⌊u * x s 1⌋, ⌊u * x s 2⌋]) c 0 fun s => by
        have : 0 ≤ ⌊u * x s 0⌋ := Int.floor_nonneg.2 (mul_pos hu (hx s)).le
        simpa using this
      simpa [Fintype.sum_prod_type] using this
  simpa [Fintype.sum_prod_type] using this

theorem blow_diagonal (h : Decaying D) (hP : Slow (energy D) P) (hU : (U : Filter ℕ) ≤ atTop)
    (hr : Reflective 1 D) (I : Type) [Fintype I] (x : I → Point 2) (c : I → ℝ)
    (hx : ∀ s, 0 < x s 0 + x s 1) : 0 ≤ ∑ s, ∑ t, c s * c t *
      blow D P U ![x s 0 + x t 1, x s 1 + x t 0, x s 2 - x t 2] := by
  have hf k (y : Point 2) : Measurable fun u : ℝ => ⌊u * y k⌋ :=
    (measurable_id.mul_const _).floor
  have := blow_form (K := 2) h hP hU (J := I × I) (fun j => c j.1 * c j.2)
    (fun j => ![x j.1 0 + x j.2 1, x j.1 1 + x j.2 0, x j.1 2 - x j.2 2])
    (fun j u => ![⌊u * x j.1 0⌋ + 1 + (⌊u * x j.2 1⌋ + 1),
      ⌊u * x j.1 1⌋ + 1 + (⌊u * x j.2 0⌋ + 1), ⌊u * x j.1 2⌋ - ⌊u * x j.2 2⌋])
    (fun j h0 => by
      have h1 := congrFun h0 0
      have h2 := congrFun h0 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] at h1 h2
      linarith [hx j.1, hx j.2])
    (fun j => ⟨Measurable.of_eval fun k => by
        fin_cases k
        · exact ((hf _ _).add_const 1).add ((hf _ _).add_const 1)
        · exact ((hf _ _).add_const 1).add ((hf _ _).add_const 1)
        · exact (hf _ _).sub (hf _ _), fun u _ k => by
        fin_cases k
        · simpa [mul_add] using abs_floor_add (u * x j.1 0) (u * x j.2 1)
        · simpa [mul_add] using abs_floor_add (u * x j.1 1) (u * x j.2 0)
        · simpa [mul_sub] using abs_floor_sub (u * x j.1 2) (u * x j.2 2)⟩)
    fun u hu => by
      have := hr.diagonal I (fun s => ![⌊u * x s 0⌋ + 1, ⌊u * x s 1⌋ + 1, ⌊u * x s 2⌋]) c 0
        fun s => by
          have h1 := Int.lt_floor_add_one (u * x s 0)
          have h2 := Int.lt_floor_add_one (u * x s 1)
          have h3 : 0 < u * x s 0 + u * x s 1 := by rw [← mul_add]; exact mul_pos hu (hx s)
          have h4 : (0:ℝ) < ((⌊u * x s 0⌋ + 1 + (⌊u * x s 1⌋ + 1) : ℤ) : ℝ) := by
            push_cast; linarith
          have h5 : 0 < ⌊u * x s 0⌋ + 1 + (⌊u * x s 1⌋ + 1) := by exact_mod_cast h4
          simpa using Int.add_one_le_iff.2 h5
      simpa [Fintype.sum_prod_type] using this
  simpa [Fintype.sum_prod_type] using this

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy
end
