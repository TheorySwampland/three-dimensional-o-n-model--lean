module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Input

/-! The sum over all positions of a cloud of points of one factor for every point, a decreasing
function of the distance to the nearest other point. Integrating the point of the closest pair
costs one square, so the sum is finite as soon as the square is summable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Finset

variable {n : ℕ} {φ : Site → Site → ℝ} {q w A : ℝ} {X : Finset Site}

/-- The largest value of the kernel between the point `k` and another point, at least one. -/
def throng (φ : Site → Site → ℝ) (x : Fin n → Site) (k : Fin n) : ℝ :=
  univ.sup' ⟨k,mem_univ k⟩ fun l => if l = k then 1 else φ (x k) (x l)

theorem one_le_throng (φ : Site → Site → ℝ) (x : Fin n → Site) (k : Fin n) : 1 ≤ throng φ x k :=
  (le_of_eq (by simp)).trans
    (le_sup' (fun l => if l = k then 1 else φ (x k) (x l)) (mem_univ k))

theorem le_throng (φ : Site → Site → ℝ) (x : Fin n → Site) {k l : Fin n} (h : l ≠ k) :
    φ (x k) (x l) ≤ throng φ x k :=
  (le_of_eq (by simp [h])).trans
    (le_sup' (fun l => if l = k then 1 else φ (x k) (x l)) (mem_univ l))

theorem throng_cases (φ : Site → Site → ℝ) (x : Fin n → Site) (k : Fin n) :
    throng φ x k = 1 ∨ ∃ l, l ≠ k ∧ throng φ x k = φ (x k) (x l) := by
  obtain ⟨l,-,hl⟩ := exists_mem_eq_sup' ⟨k,mem_univ k⟩ fun l => if l = k then 1 else φ (x k) (x l)
  by_cases h : l = k
  · exact .inl (hl.trans (by simp [h]))
  · exact .inr ⟨l,h,hl.trans (by simp [h])⟩

/-- The labels left when `b` is taken away and `a` is made free. -/
def remain (S : Finset (Fin (n + 1))) (b : Fin (n + 1)) (a : Fin n) : Finset (Fin n) :=
  univ.filter fun k => b.succAbove k ∈ S ∧ k ≠ a

/-- Taking away one point of the closest pair. -/
theorem throng_remove (hq : 1 ≤ q)
    (hd : ∀ x y z, φ x y ≤ φ y z → φ x y ≤ q * φ x z) (S : Finset (Fin (n + 1)))
    (x : Fin (n + 1) → Site) : (∏ k ∈ S, throng φ x k) ≤ 1 + ∑ b, ∑ a : Fin n,
      φ (x b) (x (b.succAbove a)) ^ 2 * (q ^ n *
        ∏ k ∈ remain S b a, throng φ (fun l => x (b.succAbove l)) k) := by
  have h0 (b : Fin (n + 1)) (a : Fin n) : 0 ≤ φ (x b) (x (b.succAbove a)) ^ 2 * (q ^ n *
      ∏ k ∈ remain S b a, throng φ (fun l => x (b.succAbove l)) k) :=
    mul_nonneg (sq_nonneg _) (mul_nonneg (by positivity)
      (prod_nonneg fun k _ => zero_le_one.trans (one_le_throng _ _ k)))
  have hsum : 0 ≤ ∑ b, ∑ a : Fin n, φ (x b) (x (b.succAbove a)) ^ 2 * (q ^ n *
      ∏ k ∈ remain S b a, throng φ (fun l => x (b.succAbove l)) k) :=
    sum_nonneg fun b _ => sum_nonneg fun a _ => h0 b a
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simpa using hsum
  obtain ⟨b,hb,hmax⟩ := exists_max_image S (throng φ x) hS
  rcases throng_cases φ x b with h1 | ⟨l,hl,h1⟩
  · have h2 : ∏ k ∈ S, throng φ x k = 1 := prod_eq_one fun k hk =>
      le_antisymm ((hmax k hk).trans_eq h1) (one_le_throng φ x k)
    rw [h2]
    linarith
  obtain ⟨a,rfl⟩ := Fin.exists_succAbove_eq hl
  let y : Fin n → Site := fun l => x (b.succAbove l)
  have hb1 := one_le_throng φ x b
  have h2 (k : Fin n) : (if b.succAbove k ∈ S then throng φ x (b.succAbove k) else 1) ≤
      (if k = a then throng φ x b else 1) * (q * if k ∈ remain S b a then throng φ y k else 1) := by
    have hy := one_le_throng φ y k
    by_cases hk : b.succAbove k ∈ S
    · by_cases ha : k = a
      · subst ha
        simp only [hk,ite_true,remain,mem_filter,mem_univ,ne_eq,not_true_eq_false,and_false,
          ite_false,mul_one]
        exact (hmax _ hk).trans (le_mul_of_one_le_right (by linarith) hq)
      · simp only [hk,ite_true,ha,ite_false,one_mul,remain,mem_filter,mem_univ,true_and,ne_eq,
          not_false_eq_true]
        rcases throng_cases φ x (b.succAbove k) with h3 | ⟨l,hl',h3⟩
        · rw [h3]
          nlinarith
        · rw [h3]
          by_cases hlb : l = b
          · subst hlb
            refine (hd _ _ (x (l.succAbove a)) ?_).trans
              (mul_le_mul_of_nonneg_left (le_throng φ y (Ne.symm ha)) (by linarith))
            rw [← h3,← h1]
            exact hmax _ hk
          · obtain ⟨m,rfl⟩ := Fin.exists_succAbove_eq hlb
            have h4 : m ≠ k := fun h => hl' (h ▸ rfl)
            have h5 : φ (y k) (y m) ≤ throng φ y k := le_throng φ y h4
            exact h5.trans (le_mul_of_one_le_left (by linarith) hq)
    · have h3 : k ∉ remain S b a := by simp [remain,hk]
      simp only [hk,ite_false,h3,mul_one]
      split_ifs
      · nlinarith
      · linarith
  have h3 : ∏ k ∈ S, throng φ x k = ∏ k, if k ∈ S then throng φ x k else 1 := by
    rw [prod_ite_mem,univ_inter]
  have h4 : ∏ k ∈ S, throng φ x k ≤ φ (x b) (x (b.succAbove a)) ^ 2 * (q ^ n *
      ∏ k ∈ remain S b a, throng φ y k) := by
    rw [h3,Fin.prod_univ_succAbove _ b,ite_eq_left hb]
    refine (mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun k _ => ?_) fun k _ => h2 k)
      (by linarith)).trans_eq ?_
    · split_ifs
      · exact zero_le_one.trans (one_le_throng φ x _)
      · exact zero_le_one
    · rw [prod_mul_distrib,prod_mul_distrib,prod_ite_eq',ite_eq_left (mem_univ a),prod_const,
        prod_ite_mem,univ_inter,card_univ,Fintype.card_fin,h1]
      ring
  refine h4.trans (le_trans ?_ (le_add_of_nonneg_left zero_le_one))
  exact (single_le_sum (fun a _ => h0 b a) (mem_univ a)).trans
    (single_le_sum (fun b _ => sum_nonneg fun a _ => h0 b a) (mem_univ b))

/-- The bound of the cloud. -/
def cloud (q A : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => A ^ (n + 1) + (n + 1) * n * (A * (q ^ n * cloud q A n))

theorem sum_insert (b : Fin (n + 1)) (F : (Fin (n + 1) → Site) → ℝ) :
    ∑ x ∈ Fintype.piFinset (fun _ : Fin (n + 1) => X), F x =
      ∑ y ∈ Fintype.piFinset (fun _ : Fin n => X), ∑ z ∈ X, F (b.insertNth z y) := by
  rw [← sum_product_right' X (Fintype.piFinset fun _ : Fin n => X) fun z y => F (b.insertNth z y)]
  symm
  refine sum_equiv (Fin.insertNthEquiv (fun _ => Site) b) (fun p => ?_) fun p _ => rfl
  simp [Fintype.mem_piFinset,Fin.forall_iff_succAbove b]

theorem throng_sum (hq : 1 ≤ q)
    (hd : ∀ x y z, φ x y ≤ φ y z → φ x y ≤ q * φ x z) (hw : 0 ≤ w) (hA : 1 ≤ A)
    (h1 : X.card * w ≤ A) (h2 : ∀ y ∈ X, ∑ z ∈ X, w * φ z y ^ 2 ≤ A) (n : ℕ) :
    ∀ S : Finset (Fin n), ∑ x ∈ Fintype.piFinset (fun _ : Fin n => X),
      w ^ n * ∏ k ∈ S, throng φ x k ≤ cloud q A n := by
  induction n with
  | zero =>
    intro S
    simp [cloud,eq_empty_of_isEmpty S]
  | succ n ih =>
    intro S
    have hc (x : Fin n → Site) (T : Finset (Fin n)) : 0 ≤ ∏ k ∈ T, throng φ x k :=
      prod_nonneg fun k _ => zero_le_one.trans (one_le_throng _ _ k)
    refine (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (throng_remove hq hd S x)
      (pow_nonneg hw _)).trans ?_
    simp only [mul_add,mul_one,sum_add_distrib,mul_sum]
    refine add_le_add ?_ ?_
    · rw [sum_const,Fintype.card_piFinset_const,nsmul_eq_mul]
      push_cast
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) h1 _
    · rw [sum_comm]
      have h3 (b : Fin (n + 1)) (a : Fin n) : ∑ x ∈ Fintype.piFinset (fun _ : Fin (n + 1) => X),
          w ^ (n + 1) * (φ (x b) (x (b.succAbove a)) ^ 2 * (q ^ n *
            ∏ k ∈ remain S b a, throng φ (fun l => x (b.succAbove l)) k)) ≤
              A * (q ^ n * cloud q A n) := by
        rw [sum_insert b]
        simp only [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
        calc _ = ∑ y ∈ Fintype.piFinset (fun _ : Fin n => X), (∑ z ∈ X, w * φ z (y a) ^ 2) *
              (q ^ n * (w ^ n * ∏ k ∈ remain S b a, throng φ y k)) := by
              refine sum_congr rfl fun y _ => ?_
              rw [sum_mul]
              exact sum_congr rfl fun z _ => by ring
          _ ≤ ∑ y ∈ Fintype.piFinset (fun _ : Fin n => X), A *
              (q ^ n * (w ^ n * ∏ k ∈ remain S b a, throng φ y k)) := by
              refine sum_le_sum fun y hy => mul_le_mul_of_nonneg_right
                (h2 _ (Fintype.mem_piFinset.mp hy a)) ?_
              have := hc y (remain S b a)
              positivity
          _ = A * (q ^ n * ∑ y ∈ Fintype.piFinset (fun _ : Fin n => X),
              w ^ n * ∏ k ∈ remain S b a, throng φ y k) := by
              rw [mul_sum,mul_sum]
          _ ≤ _ := by
              gcongr
              exact ih _
      refine (sum_le_sum fun b _ => (sum_comm.trans_le (sum_le_sum fun a _ => h3 b a))).trans_eq ?_
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      push_cast
      ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
