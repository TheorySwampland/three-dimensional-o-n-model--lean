module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Affinity.Exchange

/-! The comparison of plateau/affinity.md (5) for fixed vectors and pair tensors, before
the average over the random functional. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Affinity

open scoped ComplexConjugate


variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Nonempty κ]
  {Q : ι → ι → κ → κ → ℂ} {x y : ι → κ → ℂ} {C : ι → ι → ℝ} {u : ι → ℝ} {e : κ → ℂ} {δ : ℝ}

/-- The change of the full tensor when the free vectors move along `u k * e`. -/
def shift (Q : ι → ι → κ → κ → ℂ) (x : ι → κ → ℂ) (u : ι → ℝ) (e : κ → ℂ) (T : Finset ι)
    (α : ι → κ) : ℂ :=
  ∑ k ∈ T, (u k : ℂ) * (e (α k) * tensor Q x (T.erase k) α)

/-- The mixed overlap of the two tensors and their derivatives. -/
def overlap (P D : (ι → κ) → ℂ) : ℝ := (∑ α, conj (P α) * D α).re

theorem norm_shift_le {B : (ι → κ) → (ι → κ) → ℂ} (hB : Twist B)
    (hQ : ∀ i j c d, Q i j c d = Q j i d c)
    (hC : ∀ i j, 0 ≤ C i j) (hq : ∀ i j, i ≠ j → ∑ c, ∑ d, ‖Q i j c d‖ ^ 2 ≤ C i j ^ 2)
    (hu : ∀ k, 0 ≤ u k) (he : ∑ c, ‖e c‖ ^ 2 = 1)
    (hx : ∀ k c, y k c - x k c = ((-δ * u k : ℝ) : ℂ) * e c) :
    ‖form B (fun α β => shift Q x u e Finset.univ α * tensor Q y Finset.univ β) -
        form B (fun α β => tensor Q x Finset.univ α * shift Q y u e Finset.univ β)‖ ≤
      |δ| * paths C u (level Q x y) Finset.univ := by
  have hz (k : ι) : Good ∅ k 1 fun α _ : ι → κ => e (α k) := by
    have hr : Reads (insert k ∅) fun α : ι → κ => e (α k) := fun α β h => by
      simp only [h k (Finset.mem_insert_self k ∅)]
    refine ⟨fun _ => hr, fun _ _ _ _ => rfl, ∅, fun α => e (α k), fun _ => 1, le_rfl, hr,
      fun _ _ _ => rfl, ?_, fun α β => ?_⟩
    · rw [LawfulSingleton.insert_empty_eq, size_single, he, one_mul]
      refine le_of_eq ?_
      have hc : (Fintype.card κ : ℝ) ^ Fintype.card ι ≠ 0 :=
        pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      simp [size, hc]
    · rw [mix_not (Finset.notMem_empty k), mul_one]
  have hs (k : ι) : form B (fun α β => tensor Q x Finset.univ α *
      (e (β k) * tensor Q y (Finset.univ.erase k) β)) = form B fun α β => e (α k) *
        (tensor Q x Finset.univ (mix {k} α β) * tensor Q y (Finset.univ.erase k) β) := by
    rw [← hB.form_swap {k}]
    refine form_congr fun α β => ?_
    rw [mix_mem (Finset.mem_singleton_self k), tensor_mix (Finset.notMem_erase k _)]
    ring
  have hd : form B (fun α β => shift Q x u e Finset.univ α * tensor Q y Finset.univ β) -
      form B (fun α β => tensor Q x Finset.univ α * shift Q y u e Finset.univ β) =
      ∑ k, (u k : ℂ) * defect B Q x y k (Finset.univ.erase k) fun α _ => e (α k) := by
    have h1 : form B (fun α β => shift Q x u e Finset.univ α * tensor Q y Finset.univ β) =
        ∑ k, (u k : ℂ) * form B fun α β => e (α k) *
          (tensor Q x (Finset.univ.erase k) α * tensor Q y Finset.univ β) := by
      simp only [form, shift, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have h2 : form B (fun α β => tensor Q x Finset.univ α * shift Q y u e Finset.univ β) =
        ∑ k, (u k : ℂ) * form B fun α β => tensor Q x Finset.univ α *
          (e (β k) * tensor Q y (Finset.univ.erase k) β) := by
      simp only [form, shift, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hs, ← mul_sub, ← form_sub, defect, Finset.insert_erase (Finset.mem_univ k)]
    congr 1
    exact form_congr fun α β => by ring
  rw [hd, paths, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hu k)]
  have h3 := norm_defect_le hB hQ hC hq hu he hx _ (Finset.univ.erase k) rfl ∅ k 1 _ zero_le_one
    (Finset.notMem_erase k _) (Finset.notMem_empty k) (Finset.disjoint_empty_left _)
    (by ext i; by_cases hi : i = k <;> simp [hi]) (hz k)
  calc _ ≤ u k * (1 * (|δ| * route C u (level Q x y) k (Finset.univ.erase k))) :=
        mul_le_mul_of_nonneg_left h3 (hu k)
    _ = _ := by ring

/-- The comparison for one realization, with the logarithmic derivatives multiplied out. -/
theorem pointwise (hQ : ∀ i j c d, Q i j c d = Q j i d c)
    (hC : ∀ i j, 0 ≤ C i j) (hq : ∀ i j, i ≠ j → ∑ c, ∑ d, ‖Q i j c d‖ ^ 2 ≤ C i j ^ 2)
    (hu : ∀ k, 0 ≤ u k) (he : ∑ c, ‖e c‖ ^ 2 = 1)
    (hx : ∀ k c, y k c - x k c = ((-δ * u k : ℝ) : ℂ) * e c) :
    size Finset.univ (tensor Q y Finset.univ) *
        overlap (tensor Q x Finset.univ) (shift Q x u e Finset.univ) -
      size Finset.univ (tensor Q x Finset.univ) *
        overlap (tensor Q y Finset.univ) (shift Q y u e Finset.univ) ≤
      √(size Finset.univ (tensor Q x Finset.univ)) * √(size Finset.univ (tensor Q y Finset.univ)) *
        (|δ| * paths C u (level Q x y) Finset.univ) := by
  set X := tensor Q x Finset.univ
  set Y := tensor Q y Finset.univ
  set p := √(size Finset.univ X)
  set q := √(size Finset.univ Y)
  have hp : p * p = size Finset.univ X := Real.mul_self_sqrt (size_nonneg _ _)
  have hr : q * q = size Finset.univ Y := Real.mul_self_sqrt (size_nonneg _ _)
  have hs (Z : (ι → κ) → ℂ) : (∑ α, conj (Z α) * Z α) = (size Finset.univ Z : ℂ) := by
    rw [size_univ, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun α _ => by
      rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  obtain ⟨B, hB, h1, h2⟩ := exists_twist (fun α => (q : ℂ) * X α + p * Y α)
    (fun α => (q : ℂ) * X α - p * Y α) (by
      have h0 : (∑ α, conj ((q : ℂ) * X α + p * Y α) * ((q : ℂ) * X α - p * Y α)) =
          (q : ℂ) * q * (∑ α, conj (X α) * X α) - (p : ℂ) * p * (∑ α, conj (Y α) * Y α) +
            (q : ℂ) * p * ((∑ α, conj (Y α) * X α) - ∑ α, conj (X α) * Y α) := by
        simp only [Finset.mul_sum, mul_sub, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun α _ => ?_
        simp only [map_add, map_mul, Complex.conj_ofReal]
        ring
      have h3 : (∑ α, conj (Y α) * X α) = conj (∑ α, conj (X α) * Y α) := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun α _ => by rw [map_mul, Complex.conj_conj, mul_comm]
      rw [h0, hs, hs, h3, ← hp, ← hr]
      simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.sub_im, Complex.mul_im,
        Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
      ring)
  set X' := shift Q x u e Finset.univ
  set Y' := shift Q y u e Finset.univ
  have hl (r s : ℂ) (D : (ι → κ) → ℂ) : form B (fun α β => (r * X α + s * Y α) * D β) =
      r * form B (fun α β => X α * D β) + s * form B fun α β => Y α * D β := by
    simp only [form, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hj (r s : ℝ) (D : (ι → κ) → ℂ) : (∑ α, conj ((r : ℂ) * X α + s * Y α) * D α) =
      r * (∑ α, conj (X α) * D α) + s * ∑ α, conj (Y α) * D α := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by
      simp only [map_add, map_mul, Complex.conj_ofReal]
      ring
  have g1 (D : (ι → κ) → ℂ) := (hl q p D).symm.trans ((h1 D).trans (hj q p D))
  have g2 (D : (ι → κ) → ℂ) : (q : ℂ) * form B (fun α β => X α * D β) -
      p * form B (fun α β => Y α * D β) =
      -(q * (∑ α, conj (X α) * D α) - p * ∑ α, conj (Y α) * D α) := by
    have h3 := hj q (-p) D
    have h4 := hl q (-p) D
    simp only [Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg] at h3 h4
    rw [← h4, ← h3]
    exact h2 D
  have e1 : (p : ℂ) * form B (fun α β => Y α * X' β) = q * ∑ α, conj (X α) * X' α := by
    linear_combination (g1 X' - g2 X') / 2
  have e2 : (q : ℂ) * form B (fun α β => X α * Y' β) = p * ∑ α, conj (Y α) * Y' α := by
    linear_combination (g1 Y' + g2 Y') / 2
  have e3 : form B (fun α β => X' α * Y β) = form B fun α β => Y α * X' β := by
    rw [← hB.form_swap Finset.univ]
    exact form_congr fun α β => by
      rw [show mix Finset.univ α β = β from funext fun k => mix_mem (Finset.mem_univ k) _ _,
        show mix Finset.univ β α = α from funext fun k => mix_mem (Finset.mem_univ k) _ _, mul_comm]
  have hb := norm_shift_le hB hQ hC hq hu he hx
  have e4 : ((p * q : ℝ) : ℂ) * (form B (fun α β => X' α * Y β) - form B fun α β => X α * Y' β) =
      ((q * q : ℝ) : ℂ) * (∑ α, conj (X α) * X' α) - ((p * p : ℝ) : ℂ) * ∑ α, conj (Y α) * Y' α := by
    rw [e3]
    push_cast
    linear_combination (q : ℂ) * e1 - (p : ℂ) * e2
  have e5 := congrArg Complex.re e4
  rw [Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul, hp, hr]
    at e5
  rw [overlap, overlap, ← e5]
  exact mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans hb)
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Affinity
end
