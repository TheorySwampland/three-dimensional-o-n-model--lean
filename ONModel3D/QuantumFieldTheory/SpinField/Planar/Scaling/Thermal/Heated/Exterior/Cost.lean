module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Split

/-! Uniform pair costs with arbitrary normalizing factor per pair.
Only pairs of opposite signs matter. The labels may repeat within
either sign. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior

open NonGaussian Bridge Bridge.Sector

variable {I E : Type} [Fintype I] {p n : I → ℕ} {k : ℕ} {D r : ℝ}

def cost (D : ℝ) (k : ℕ) : ℝ := k.factorial * D^k

theorem cost_nonneg (hD : 0 ≤ D) (k : ℕ) : 0 ≤ cost D k :=
  mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hD _)

theorem cost_succ (D : ℝ) (k : ℕ) : cost D (k+1) = ((k:ℝ)+1) * (cost D k * D) := by
  simp only [cost,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ]
  ring

theorem empty (hp : ∑ i, p i = 0) : p = 0 := by
  funext i
  exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (f := p)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hp.le)

theorem pick (hp : ∑ i, p i = k+1) : ∃ i, p i ≠ 0 := by
  by_contra! h
  simp [h] at hp

theorem weighted {F : I → ℝ} {C : ℝ} (hn : ∑ i, n i = k)
    (h : ∀ b, n b ≠ 0 → F b ≤ C) :
    ∑ b, (n b : ℝ) * F b ≤ (k : ℝ) * C := by
  rw [← hn,Nat.cast_sum,Finset.sum_mul]
  refine Finset.sum_le_sum fun b _ => ?_
  by_cases hb : n b = 0
  · simp [hb]
  exact mul_le_mul_of_nonneg_left (h b hb) (Nat.cast_nonneg _)

variable [DecidableEq I]

theorem less (hp : ∑ i, p i = k+1) {a : I} (ha : p a ≠ 0) :
    ∑ i, (p - Pi.single a 1 : I → ℕ) i = k := by
  apply Nat.add_right_cancel (m := 1)
  rw [← hp]
  conv_rhs => rw [← restore_single ha]
  simp [Finset.sum_add_distrib,Pi.single_apply]

omit [Fintype I] in
theorem keep {a i : I} (hi : (p - Pi.single a 1 : I → ℕ) i ≠ 0) : p i ≠ 0 := by
  intro hz
  simp [Pi.sub_apply,hz] at hi

variable [Fintype E] (g : Graph I E)

theorem bound (hr : 0 < r) (hD : 0 ≤ D)
    (hp : ∑ i, p i = k) (hn : ∑ i, n i = k)
    (h : ∀ i, p i ≠ 0 → ∀ j, n j ≠ 0 → r * response g 1 i j ≤ D) :
    r^k * residual g 1 p n ≤ cost D k := by
  induction k generalizing p n with
  | zero =>
    rw [empty hp,empty hn,residual_zero]
    simp [cost]
  | succ k ih =>
    obtain ⟨a,ha⟩ := pick hp
    let p' : I → ℕ := p - Pi.single a 1
    have he : p = p' + Pi.single a 1 := (restore_single ha).symm
    rw [he,cost_succ]
    refine (mul_le_mul_of_nonneg_left (residual_extract g zero_le_one p' n a)
      (pow_nonneg hr.le _)).trans ?_
    have hw (b : I) (hb : n b ≠ 0) : r^k * residual g 1 p' (n - Pi.single b 1) *
        (r * response g 1 a b) ≤ cost D k * D := by
      have hl := ih (less hp ha) (less hn hb) (fun i hi j hj => h i (keep hi) j (keep hj))
      exact mul_le_mul hl (h a ha b hb) (mul_nonneg hr.le (response_nonneg _ _ _ _))
        (cost_nonneg hD _)
    refine le_trans ?_ (by simpa only [Nat.cast_succ] using weighted hn hw)
    rw [Finset.mul_sum]
    exact le_of_eq (Finset.sum_congr rfl fun b _ => by rw [pow_succ]; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior
end
