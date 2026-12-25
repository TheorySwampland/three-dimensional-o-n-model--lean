module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment.Mixed
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment.Center

/-! The mixed tensor under one actual history, centred at the mean of the history,
non-gaussianity/positive/polynomial.md (5), (6). The statement (2) is in `Mixed`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment

open Finset

open MeasureTheory ProbabilityTheory

variable {P S α β : Type} [MeasurableSpace P] [MeasurableSpace S] [Fintype α] [Fintype β]

namespace Data

variable (X : Data P S α β) (κ : Kernel P S) [IsMarkovKernel κ]

/-- The distance of the conditional mean from a fixed vector. -/
def drift (o : α → ℝ) (p : P) (a : α) : ℝ := mean (κ p) (X.U p) a - o a

/-- The mean of the centred vector in the slots `A` with the second vector. -/
def part {c : ℕ} (A : Finset (Fin c)) (v : Fin c → α) (k : β) (p : P) : ℝ :=
  ∫ s, (∏ i ∈ A, dev (κ p) (X.U p) s (v i)) * X.F p s k ∂κ p

/-- The scalar product of the mean tensors at two points. -/
def inner (a : ℕ) (x : P × P) : ℝ :=
  ∑ v : Fin a → α, ∑ k, X.part κ univ v k x.1 * X.part κ univ v k x.2

omit [Fintype α] [Fintype β] in
theorem drift_bounded (o : α → ℝ) (a : α) : Bounded fun p => X.drift κ o p a :=
  ((X.hU a).kernel κ).sub (.const _)

omit [Fintype α] [Fintype β] in
theorem part_bounded {c : ℕ} (A : Finset (Fin c)) (v : Fin c → α) (k : β) :
    Bounded (X.part κ A v k) :=
  ((Bounded.prod _ fun i => X.dev_joint κ (v i)).mul (X.hF k)).kernel κ

theorem inner_bounded (a : ℕ) : Bounded (X.inner κ a) :=
  Bounded.sum _ fun v => Bounded.sum _ fun k =>
    ((X.part_bounded κ univ v k).comp measurable_fst).mul
      ((X.part_bounded κ univ v k).comp measurable_snd)

omit [IsMarkovKernel κ] in
theorem moment_eq (a : ℕ) (p : P) :
    X.moment κ a p = ∑ v : Fin a → α, ∑ k, X.part κ univ v k p ^ 2 := by
  simp [moment, tensor, entry, part]

omit [IsMarkovKernel κ] in
theorem inner_sq_le (a : ℕ) (x : P × P) :
    X.inner κ a x ^ 2 ≤ X.moment κ a x.1 * X.moment κ a x.2 := by
  rw [moment_eq, moment_eq, inner]
  simp_rw [← Fintype.sum_prod_type']
  exact sum_mul_sq_le_sq_mul_sq _ _ _

/-- All splittings with the same number of slots give the same scalar product. -/
theorem sum_part_eq {c : ℕ} (A : Finset (Fin c)) (y : α → ℝ) (x : P × P) :
    ∑ v : Fin c → α, ∑ k, (∏ i ∈ Aᶜ, y (v i)) * (X.part κ A v k x.1 * X.part κ A v k x.2) =
      (∑ a, y a) ^ #Aᶜ * X.inner κ #A x := by
  have hd (p : P) (a : α) := dev_bounded (ν := κ p) (X.sliceU p) a
  have h1 := sum_entry_eq (κ x.1) (κ x.2) (hd x.1) (hd x.2) (X.sliceF x.1) (X.sliceF x.2) y A
  have h2 := sum_entry_eq (κ x.1) (κ x.2) (hd x.1) (hd x.2) (X.sliceF x.1) (X.sliceF x.2) y
    (univ : Finset (Fin #A))
  simp only [compl_univ, prod_empty, one_mul, card_empty, pow_zero, card_univ,
    Fintype.card_fin] at h2
  have h3 : X.inner κ #A x = _ := h2
  rw [h3]
  exact h1

variable (l : Measure P) [IsProbabilityMeasure l]

/-- The square norm of one term of the expansion. -/
theorem sqrt_term_le {g : P → ℝ} (hg : Bounded g) (g0 : ∀ p, 0 ≤ g p) (g1 : ∀ p, g p ≤ 1)
    (o : α → ℝ) {t : ℝ} (ht : 0 ≤ t) {c : ℕ}
    (h : ∀ b, 1 ≤ b → b ≤ c → ∫ x : P × P, g x.1 * g x.2 *
      (∑ a, X.drift κ o x.1 a * X.drift κ o x.2 a) ^ (2 * b) ∂l.prod l ≤ (t ^ 2) ^ (2 * b))
    (A : Finset (Fin c)) :
    Real.sqrt (∑ x : (Fin c → α) × β, (∫ p, g p * (∏ i ∈ Aᶜ, X.drift κ o p (x.1 i)) *
      X.part κ A x.1 x.2 p ∂l) ^ 2) ≤ t ^ #Aᶜ * Real.sqrt (∫ p, X.moment κ #A p ∂l) := by
  let D : P × P → ℝ := fun x => ∑ a, X.drift κ o x.1 a * X.drift κ o x.2 a
  have hD : Bounded D := Bounded.sum _ fun a => ((X.drift_bounded κ o a).comp measurable_fst).mul
    ((X.drift_bounded κ o a).comp measurable_snd)
  have hG : Bounded fun x : P × P => g x.1 * g x.2 :=
    (hg.comp measurable_fst).mul (hg.comp measurable_snd)
  have hE (v : Fin c → α) (k : β) : Bounded fun p => g p * (∏ i ∈ Aᶜ, X.drift κ o p (v i)) *
      X.part κ A v k p :=
    (hg.mul (Bounded.prod _ fun i => X.drift_bounded κ o (v i))).mul (X.part_bounded κ A v k)
  have hm := X.moment_bounded κ #A
  have m0 : 0 ≤ ∫ p, X.moment κ #A p ∂l := integral_nonneg fun p => tensor_nonneg _ _ _ _ _
  have total : ∑ x : (Fin c → α) × β, (∫ p, g p * (∏ i ∈ Aᶜ, X.drift κ o p (x.1 i)) *
      X.part κ A x.1 x.2 p ∂l) ^ 2 =
      ∫ x, (g x.1 * g x.2 * D x ^ #Aᶜ) * X.inner κ #A x ∂l.prod l := by
    have pt (x : P × P) : (g x.1 * g x.2 * D x ^ #Aᶜ) * X.inner κ #A x =
        ∑ w : (Fin c → α) × β, (g x.1 * (∏ i ∈ Aᶜ, X.drift κ o x.1 (w.1 i)) *
          X.part κ A w.1 w.2 x.1) * (g x.2 * (∏ i ∈ Aᶜ, X.drift κ o x.2 (w.1 i)) *
            X.part κ A w.1 w.2 x.2) := by
      rw [mul_assoc, ← X.sum_part_eq κ A (fun a => X.drift κ o x.1 a * X.drift κ o x.2 a) x,
        ← Fintype.sum_prod_type', mul_sum]
      refine sum_congr rfl fun w _ => ?_
      rw [prod_mul_distrib]; ring
    simp_rw [pt]
    rw [integral_finsetSum _ fun w _ => (((hE w.1 w.2).comp measurable_fst).mul
      ((hE w.1 w.2).comp measurable_snd)).integrable _]
    refine sum_congr rfl fun w _ => ?_
    rw [sq]
    exact (integral_pair_mul _ _ l).symm
  have first : ∫ x, (g x.1 * g x.2 * D x ^ #Aᶜ) ^ 2 ∂l.prod l ≤ (t ^ 2) ^ (2 * #Aᶜ) := by
    have le (x : P × P) : (g x.1 * g x.2 * D x ^ #Aᶜ) ^ 2 ≤ g x.1 * g x.2 * D x ^ (2 * #Aᶜ) := by
      have a0 : 0 ≤ g x.1 * g x.2 := mul_nonneg (g0 _) (g0 _)
      have a1 : g x.1 * g x.2 ≤ 1 := (mul_le_of_le_one_left (g0 _) (g1 _)).trans (g1 _)
      rw [mul_pow, ← pow_mul, mul_comm #Aᶜ 2]
      refine mul_le_mul_of_nonneg_right ?_ ((even_two_mul _).pow_nonneg _)
      rw [sq]; exact mul_le_of_le_one_left a0 a1
    refine (integral_mono (((hG.mul (hD.pow _)).pow 2).integrable _)
      ((hG.mul (hD.pow _)).integrable _) le).trans ?_
    rcases Nat.eq_zero_or_pos #Aᶜ with z | z
    · rw [z]
      simp only [mul_zero, pow_zero, mul_one]
      refine (integral_mono (hG.integrable _) (integrable_const 1) fun x =>
        (mul_le_of_le_one_left (g0 _) (g1 _)).trans (g1 _)).trans (le_of_eq (by simp))
    · exact h _ z (by simpa using card_le_univ Aᶜ)
  have second : ∫ x, X.inner κ #A x ^ 2 ∂l.prod l ≤ (∫ p, X.moment κ #A p ∂l) ^ 2 := by
    refine (integral_mono (((X.inner_bounded κ #A).pow 2).integrable _)
      (((hm.comp measurable_fst).mul (hm.comp measurable_snd)).integrable _)
        (X.inner_sq_le κ #A)).trans (le_of_eq ?_)
    rw [sq]; exact integral_pair_mul _ _ l
  have bound : ∫ x, (g x.1 * g x.2 * D x ^ #Aᶜ) * X.inner κ #A x ∂l.prod l ≤
      (t ^ #Aᶜ) ^ 2 * ∫ p, X.moment κ #A p ∂l := by
    refine le_of_abs_le (abs_le_of_sq_le_sq ?_ (by positivity))
    refine (integral_mul_sq_le (l.prod l) (hG.mul (hD.pow _)) (X.inner_bounded κ #A)).trans ?_
    refine (mul_le_mul first second (integral_nonneg fun _ => sq_nonneg _) (by positivity)).trans
      (le_of_eq ?_)
    ring
  rw [total]
  refine (Real.sqrt_le_sqrt bound).trans (le_of_eq ?_)
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

/-- polynomial.md (6) for a general size of the drift. -/
theorem sqrt_shift_le {g : P → ℝ} (hg : Bounded g) (g0 : ∀ p, 0 ≤ g p) (g1 : ∀ p, g p ≤ 1)
    (o : α → ℝ) {t : ℝ} (ht : 0 ≤ t) {c : ℕ}
    (h : ∀ b, 1 ≤ b → b ≤ c → ∫ x : P × P, g x.1 * g x.2 *
      (∑ a, X.drift κ o x.1 a * X.drift κ o x.2 a) ^ (2 * b) ∂l.prod l ≤ (t ^ 2) ^ (2 * b)) :
    Real.sqrt (∑ v : Fin c → α, ∑ k, (∫ p, g p *
        ∫ s, (∏ i, (X.U p s (v i) - o (v i))) * X.F p s k ∂κ p ∂l) ^ 2) ≤
      ∑ a ∈ range (c + 1), (c.choose a : ℝ) *
        (t ^ (c - a) * Real.sqrt (∫ p, X.moment κ a p ∂l)) := by
  have split (w : (Fin c → α) × β) : ∫ p, g p *
      ∫ s, (∏ i, (X.U p s (w.1 i) - o (w.1 i))) * X.F p s w.2 ∂κ p ∂l =
      ∑ A ∈ (univ : Finset (Fin c)).powerset, ∫ p, g p * (∏ i ∈ Aᶜ, X.drift κ o p (w.1 i)) *
        X.part κ A w.1 w.2 p ∂l := by
    rw [← integral_finsetSum _ fun A _ => ((hg.mul (Bounded.prod _ fun i =>
      X.drift_bounded κ o (w.1 i))).mul (X.part_bounded κ A w.1 w.2)).integrable _]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    have pt (s : S) : (∏ i, (X.U p s (w.1 i) - o (w.1 i))) * X.F p s w.2 =
        ∑ A ∈ (univ : Finset (Fin c)).powerset, (∏ i ∈ Aᶜ, X.drift κ o p (w.1 i)) *
          ((∏ i ∈ A, dev (κ p) (X.U p) s (w.1 i)) * X.F p s w.2) := by
      have e : ∏ i, (X.U p s (w.1 i) - o (w.1 i)) =
          ∏ i, (dev (κ p) (X.U p) s (w.1 i) + X.drift κ o p (w.1 i)) :=
        prod_congr rfl fun i _ => by unfold dev drift; ring
      rw [e, prod_add, sum_mul]
      refine sum_congr rfl fun A _ => ?_
      rw [compl_eq_univ_sdiff]; ring
    beta_reduce
    simp_rw [pt]
    rw [integral_finsetSum _ fun A _ => (((Bounded.prod _ fun i =>
      dev_bounded (ν := κ p) (X.sliceU p) (w.1 i)).mul (X.sliceF p w.2)).const_mul _).integrable _,
      mul_sum]
    refine sum_congr rfl fun A _ => ?_
    rw [integral_const_mul, part]; ring
  rw [← Fintype.sum_prod_type' (f := fun (v : Fin c → α) (k : β) => (∫ p, g p *
    ∫ s, (∏ i, (X.U p s (v i) - o (v i))) * X.F p s k ∂κ p ∂l) ^ 2)]
  simp_rw [split]
  refine (sqrt_sum_sq_le _ _).trans ((sum_le_sum fun A _ =>
    X.sqrt_term_le κ l hg g0 g1 o ht h A).trans (le_of_eq ?_))
  have := sum_powerset_apply_card (fun a => t ^ (c - a) * Real.sqrt (∫ p, X.moment κ a p ∂l))
    (x := (univ : Finset (Fin c)))
  simp only [card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  rw [← this]
  exact sum_congr rfl fun A _ => by rw [card_compl, Fintype.card_fin]

end Data

/-- non-gaussianity/positive/polynomial.md (6). `l` is the law of the conditioning
under the given history, `g` a weight between zero and one and `o` the mean of the
vector under the history. -/
theorem history_moment (X : Data P S α β) (κ : Kernel P S) [IsMarkovKernel κ] (l : Measure P)
    [IsProbabilityMeasure l] {g : P → ℝ} (hg : Bounded g) (g0 : ∀ p, 0 ≤ g p) (g1 : ∀ p, g p ≤ 1)
    (o : α → ℝ) {j : ℕ}
    (h : ∀ b, 1 ≤ b → b ≤ j → ∫ x : P × P, g x.1 * g x.2 *
      (∑ a, (mean (κ x.1) (X.U x.1) a - o a) * (mean (κ x.2) (X.U x.2) a - o a)) ^ (2 * b)
        ∂l.prod l ≤ ((j:ℝ) ^ (0.53:ℝ)) ^ (2 * b)) {c : ℕ} (hc : c ≤ j) :
    Real.sqrt (∑ v : Fin c → α, ∑ k, (∫ p, g p *
        ∫ s, (∏ i, (X.U p s (v i) - o (v i))) * X.F p s k ∂κ p ∂l) ^ 2) ≤
      ∑ a ∈ range (c + 1), (c.choose a : ℝ) * (j:ℝ) ^ (0.265 * ((c:ℝ) - a)) *
        Real.sqrt (∫ p, X.moment κ a p ∂l) := by
  have J0 : (0:ℝ) ≤ j := Nat.cast_nonneg j
  have e : ((j:ℝ) ^ (0.265:ℝ)) ^ 2 = (j:ℝ) ^ (0.53:ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul J0]; norm_num
  refine (X.sqrt_shift_le κ l hg g0 g1 o (t := (j:ℝ) ^ (0.265:ℝ)) (by positivity)
    fun b h1 h2 => by rw [e]; exact h b h1 (h2.trans hc)).trans (le_of_eq ?_)
  refine sum_congr rfl fun a ha => ?_
  have ha' : a ≤ c := Nat.lt_succ_iff.1 (mem_range.1 ha)
  rw [← Real.rpow_natCast, ← Real.rpow_mul J0, Nat.cast_sub ha', mul_assoc]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment
end
