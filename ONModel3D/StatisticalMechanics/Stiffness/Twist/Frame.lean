module

public import ONModel3D.StatisticalMechanics.Stiffness.Twist.Direction

/-! Three independent lattice directions for every normal, all of positive
level on it. The parallelepipeds spanned by them are used to average a kernel
around a site of the normal axis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Twist

/-- Three independent directions whose levels are positive on `vec v`. -/
def frame (v : Dir) : Fin 3 → Dir :=
  if v.1 = v.2 then ![(v.1,v.1),(v.1,v.1+1),(v.1,v.1+2)]
  else ![(v.1,v.1),(v.2,v.2),(v.1,-(v.1+v.2))]

theorem one_le_level_frame (v : Dir) (a : Fin 3) : 1 ≤ level (frame v a) (vec v) := by
  revert v a
  decide

/-- The site with the given coordinates in the frame of `v`. -/
def point (v : Dir) (t : Fin 3 → ℤ) : Site := ∑ a, t a • vec (frame v a)

theorem point_sub (v : Dir) (s t : Fin 3 → ℤ) : point v (s - t) = point v s - point v t := by
  simp only [point, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]

theorem point_add_single (v : Dir) (t : Fin 3 → ℤ) (a : Fin 3) :
    point v (t + Pi.single a 1) = point v t + vec (frame v a) := by
  simp only [point, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single a (fun b _ hb => by rw [Pi.single_eq_of_ne hb, zero_smul])
    (fun h => absurd (Finset.mem_univ a) h), Pi.single_eq_same, one_smul]

theorem point_zero (v : Dir) : point v 0 = 0 := by simp [point]

theorem point_injective (v : Dir) : Function.Injective (point v) := by
  intro s t h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp only [point, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0 h1 h2
  obtain ⟨i,j⟩ := v
  funext a
  fin_cases i <;> fin_cases j <;>
    simp [frame, vec, show (-1 : Fin 3) = 2 from rfl,
      show (-2 : Fin 3) = 1 from rfl] at h0 h1 h2 <;>
    fin_cases a <;> simp <;> omega

theorem level_point_ge (v : Dir) (b : Dir) (t : Fin 3 → ℤ) {M : ℤ} (ht : ∀ a, |t a| ≤ M) :
    -(6 * M) ≤ level b (point v t) := by
  have h (a : Fin 3) : -(2 * M) ≤ t a * level b (vec (frame v a)) := by
    have h1 := abs_level_vec_le b (frame v a)
    have h2 := mul_le_mul (ht a) h1 (abs_nonneg _) ((abs_nonneg _).trans (ht a))
    rw [← abs_mul] at h2
    have := (abs_le.mp h2).1
    linarith only [this]
  rw [point, Fin.sum_univ_three, level_add, level_add, level_smul, level_smul, level_smul]
  linarith only [h 0, h 1, h 2]

private theorem line (g : ℤ → ℝ) (M : ℕ) (δ : ℝ)
    (h : ∀ j, -(M:ℤ) ≤ j → j < M → |g (j+1) - g j| ≤ δ) (j : ℤ) (hj : |j| ≤ M) :
    |g j - g 0| ≤ M * δ := by
  have hp (n : ℕ) (hn : n ≤ M) : |g n - g 0| ≤ n * δ ∧ |g (-n) - g 0| ≤ n * δ := by
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨h1,h2⟩ := ih (by omega)
      have h3 := h n (by omega) (by omega)
      have h4 := h (-((n+1 : ℕ) : ℤ)) (by omega) (by omega)
      rw [show -((n+1 : ℕ) : ℤ) + 1 = -n by push_cast; ring, abs_sub_comm] at h4
      push_cast at h4 ⊢
      constructor
      · have := abs_sub_le (g (n+1)) (g n) (g 0)
        linarith only [this, h1, h3]
      · have := abs_sub_le (g (-(n+1))) (g (-n)) (g 0)
        linarith only [this, h2, h4]
  obtain ⟨n,rfl | rfl⟩ := j.eq_nat_or_neg
  all_goals
    simp only [abs_neg, Nat.abs_cast, Nat.cast_le] at hj
    have hd : 0 ≤ δ ∨ M = 0 := by
      by_cases h0 : M = 0
      · exact .inr h0
      · exact .inl ((abs_nonneg _).trans (h 0 (by omega) (by omega)))
    have hm : (n:ℝ) * δ ≤ M * δ := by
      rcases hd with hd | hd
      · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hd
      · rw [show n = M by omega]
  · exact (hp n hj).1.trans hm
  · exact (hp n hj).2.trans hm

/-- The oscillation of a function on a cube of coordinates from its unit steps. -/
theorem cube_oscillation (g : (Fin 3 → ℤ) → ℝ) (M : ℕ) (δ : ℝ)
    (h : ∀ t a, (∀ b, |t b| ≤ (M:ℤ)) → |g (t + Pi.single a 1) - g t| ≤ δ)
    (t : Fin 3 → ℤ) (ht : ∀ a, |t a| ≤ M) : |g t - g 0| ≤ 3 * (M * δ) := by
  have hs (s : Fin 3 → ℤ) (a : Fin 3) (hs : ∀ b, |s b| ≤ M) :
      |g s - g (Function.update s a 0)| ≤ M * δ := by
    have := line (fun j => g (Function.update s a j)) M δ (fun j h1 h2 => by
      have h3 : Function.update s a (j+1) = Function.update s a j + Pi.single a 1 := by
        funext b
        by_cases hb : b = a
        · subst hb; simp
        · simp [hb]
      simp only [h3]
      refine h _ a fun b => ?_
      by_cases hb : b = a
      · subst hb
        rw [Function.update_self, abs_le]
        omega
      · rw [Function.update_of_ne hb]
        exact hs b) (s a) (hs a)
    simpa only [Function.update_eq_self] using this
  let s1 := Function.update t 0 0
  let s2 := Function.update s1 1 0
  have hb1 : ∀ b, |s1 b| ≤ M := fun b => by
    by_cases hb : b = 0
    · subst hb; simp [s1]
    · simp only [s1, Function.update_of_ne hb]; exact ht b
  have hb2 : ∀ b, |s2 b| ≤ M := fun b => by
    by_cases hb : b = 1
    · subst hb; simp [s2]
    · simp only [s2, Function.update_of_ne hb]; exact hb1 b
  have h3 : Function.update s2 2 0 = 0 := by
    funext b
    fin_cases b <;> simp [s2, s1, Function.update]
  have e1 := hs t 0 ht
  have e2 := hs s1 1 hb1
  have e3 := hs s2 2 hb2
  rw [h3] at e3
  have q1 := abs_sub_le (g t) (g s1) (g 0)
  have q2 := abs_sub_le (g s1) (g s2) (g 0)
  linarith only [e1, e2, e3, q1, q2]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Twist
end
