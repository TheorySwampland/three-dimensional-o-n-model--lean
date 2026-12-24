module

public import ONModel3D.StatisticalMechanics.Stiffness.Twist.Axis
public import ONModel3D.StatisticalMechanics.Stiffness.Twist.Frame
public import Mathlib.Algebra.Order.Interval.Finset.SuccPred

/-! Inverse cubic decay on the normal axes. The average over two small
parallelepipeds is controlled by the quadratic form, and the oscillation of
the kernel by its earlier values on the axes. Induction on the distance closes
the estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Twist

namespace IsPositive

variable {L : Type} {G : L → L → Site → ℝ} {R : Dir → L → L} {A : ℝ}

/-- The integer coordinates of a cube with side `M`. -/
def corner (M : ℕ) : Finset (Fin 3 → ℤ) := Fintype.piFinset fun _ => Finset.Ico (0:ℤ) M

theorem card_corner (M : ℕ) : (corner M).card = M^3 := by
  simp [corner, Fintype.card_piFinset]

/-- The mean over two parallelepipeds is bounded by the quadratic form. -/
theorem mean_le (h : IsPositive G R A) (l m : L) (v : Dir) (x : Site) (M : ℕ) :
    ∑ s ∈ corner M, ∑ t ∈ corner M, G l m (x + point v (t - s)) ≤ A * (M:ℝ)^3 := by
  classical
  have h1 := h.form l m ((corner M).image (point v)) ((corner M).image fun t => x + point v t)
    (fun _ => 1) (fun _ => 1)
  have hi : Function.Injective fun t => x + point v t := fun s t e =>
    point_injective v (add_left_cancel e)
  simp only [Finset.sum_image (point_injective v).injOn, Finset.sum_image hi.injOn, one_mul,
    one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, card_corner] at h1
  rw [Real.mul_self_sqrt (Nat.cast_nonneg _)] at h1
  push_cast at h1
  refine le_trans (le_of_eq ?_) ((le_abs_self _).trans h1)
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  rw [point_sub, add_sub_assoc]

theorem le_of_oscillation (h : IsPositive G R A) (l m : L) (v : Dir) (x : Site) {M : ℕ}
    (hM : 0 < M) {δ : ℝ} (hδ : ∀ t : Fin 3 → ℤ, (∀ a, |t a| ≤ M) → ∀ a,
      |G l m (x + point v t + vec (frame v a)) - G l m (x + point v t)| ≤ δ) :
    G l m x ≤ A / (M:ℝ)^3 + 3 * (M * δ) := by
  have hm : (0:ℝ) < M := by exact_mod_cast hM
  have ho := cube_oscillation (fun t => G l m (x + point v t)) M δ fun t a ht => by
    simp only [point_add_single, ← add_assoc]
    exact hδ t ht a
  have h1 : ∑ s ∈ corner M, ∑ t ∈ corner M, (G l m x - 3 * (M * δ)) ≤
      ∑ s ∈ corner M, ∑ t ∈ corner M, G l m (x + point v (t - s)) := by
    refine Finset.sum_le_sum fun s hs => Finset.sum_le_sum fun t ht => ?_
    have h2 := ho (t - s) fun a => by
      have h3 := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hs a)
      have h4 := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp ht a)
      rw [Pi.sub_apply, _root_.abs_le]
      omega
    simp only [point_zero, add_zero] at h2
    linarith only [(_root_.abs_le.mp h2).1]
  have h2 := h1.trans (h.mean_le l m v x M)
  simp only [Finset.sum_const, nsmul_eq_mul, card_corner] at h2
  push_cast at h2
  rw [← sub_le_iff_le_add, le_div_iff₀ (pow_pos hm 3)]
  have h3 : (0:ℝ) < (M:ℝ)^3 := pow_pos hm 3
  refine le_of_mul_le_mul_left ?_ h3
  linarith only [h2]

/-- The constant of the axial decay. -/
def decayConst : ℝ := 16 * 10^18

theorem axial_decay (h : IsPositive G R A) (n : ℕ) (hn : 2 ≤ n) (v : Dir) (l : L) :
    axial G R v l n ≤ decayConst * A / (n:ℝ)^3 := by
  induction n using Nat.strong_induction_on generalizing v l with
  | ind n ih =>
  have hA := h.nonneg
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  by_cases hs : n < 10^6
  · refine (h.axial_abs_le v l n).trans ?_
    rw [le_div_iff₀ (pow_pos hn0 3)]
    have h1 : (n:ℝ) ≤ 10^6 := by exact_mod_cast hs.le
    have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn0.le h1 3) hA
    unfold decayConst
    linarith only [h2, hA]
  obtain ⟨M,hM⟩ : ∃ M, M = n / 10^6 := ⟨_,rfl⟩
  obtain ⟨p,hp⟩ : ∃ p, p = n / 10 := ⟨_,rfl⟩
  have hM0 : 0 < M := by omega
  have hp2 : 2 ≤ p := by omega
  have m0 : (0:ℝ) < M := by exact_mod_cast hM0
  have p0 : (0:ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have m1 : (M:ℝ) * 10^6 ≤ n := by exact_mod_cast (by omega : M * 10^6 ≤ n)
  have m2 : (n:ℝ) ≤ 2 * 10^6 * M := by exact_mod_cast (by omega : n ≤ 2 * 10^6 * M)
  have p1 : (n:ℝ) ≤ 20 * p := by exact_mod_cast (by omega : n ≤ 20 * p)
  let D := decayConst * A
  have hD : 0 ≤ D := mul_nonneg (by norm_num [decayConst]) hA
  have h1 := h.le_of_oscillation l (R v l) v ((n:ℤ) • vec v) hM0 (δ := 160000 * D / (n:ℝ)^4)
    fun t ht a => by
      have h2 : 2 * ((p+p : ℕ):ℤ) ≤ level (frame v a) ((n:ℤ) • vec v + point v t) := by
        have h3 := level_point_ge v (frame v a) t ht
        have h4 := mul_le_mul_of_nonneg_left (one_le_level_frame v a) (Int.natCast_nonneg n)
        rw [level_add, level_smul]
        push_cast
        omega
      have h3 := h.step_le (l := l) (m := R v l) hp2 h2 fun l => ih p (by omega) hp2 (frame v a) l
      have h4 : |G l (R v l) ((n:ℤ) • vec v + point v t + vec (frame v a)) -
          G l (R v l) ((n:ℤ) • vec v + point v t)| * p ≤ D / (p:ℝ)^3 := by
        refine le_trans ?_ h3
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (by linarith only) (abs_nonneg _)
      rw [← le_div_iff₀ p0, div_div, ← pow_succ] at h4
      refine h4.trans ?_
      rw [div_le_div_iff₀ (pow_pos p0 4) (pow_pos hn0 4)]
      have h5 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn0.le p1 4) hD
      linarith only [h5]
  have t1 : A / (M:ℝ)^3 ≤ (D/2) / (n:ℝ)^3 := by
    rw [div_le_div_iff₀ (pow_pos m0 3) (pow_pos hn0 3)]
    have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn0.le m2 3) hA
    unfold D decayConst
    linarith only [h2]
  have t2 : 3 * (M * (160000 * D / (n:ℝ)^4)) ≤ (D/2) / (n:ℝ)^3 := by
    have he : 3 * (M * (160000 * D / (n:ℝ)^4)) = (480000 * D * M / n) / (n:ℝ)^3 := by
      field_simp
      ring
    rw [he]
    refine div_le_div_of_nonneg_right ?_ (pow_nonneg hn0.le 3)
    rw [div_le_iff₀ hn0]
    have h2 := mul_le_mul_of_nonneg_left m1 hD
    linarith only [h2, mul_nonneg hD hn0.le]
  refine (h1.trans (add_le_add t1 t2)).trans_eq ?_
  rw [← add_div, add_halves]

end IsPositive

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Twist
end
