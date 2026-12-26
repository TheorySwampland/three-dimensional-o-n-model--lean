module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Information.Array

/-! The signs of a fresh group of probes retain the signal up to its amplitude.
Their exponential moments cost a further sum of squares. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Information

variable {Ω T : Type} [TopologicalSpace Ω] [Fintype T] [DecidableEq T]
  (ν E : Expectation Ω) {l : ℝ} {F : T → Ω → ℝ} (hF : ∀ t, Continuous (F t))
  (hl : ∀ t x, |l * F t x| ≤ 1 / 2)

theorem prob_direction (x : Ω) (t : T) :
    ∑ b, (group ν hF hl).prob b x * direction (b t) = l * F t x := by
  let p (u : T) (a : Bool) := chance (l * F u x) a * if u = t then direction a else 1
  have he (b : T → Bool) :
      (group ν hF hl).prob b x * direction (b t) = ∏ u, p u (b u) := by
    unfold p
    rw [Finset.prod_mul_distrib]
    simp only [Finset.prod_ite_eq', Finset.mem_univ, ite_true]
    rfl
  have hs (u : T) : ∑ a, p u a = if u = t then l * F t x else 1 := by
    by_cases h : u = t
    · subst u
      simp only [p, ite_true, sign_mean]
    · simp only [p, ite_eq_right h, mul_one, chance_sum]
  simp only [he]
  rw [← Fintype.prod_sum p]
  simp only [hs, Finset.prod_ite_eq', Finset.mem_univ, ite_true]

theorem mass_direction (t : T) :
    ∑ b, (group ν hF hl).mass E b * direction (b t) = l * E (F t) := by
  let C := group ν hF hl
  have hi (b : T → Bool) : Continuous fun x => direction (b t) * C.prob b x :=
    (C.cont _).const_mul _
  have he (x : Ω) : ∑ b, direction (b t) * C.prob b x = l * F t x := by
    simp only [mul_comm (direction _), C, prob_direction]
  have h := E.sum Finset.univ hi
  simp only [he, E.mul _ (hF t), E.mul _ (C.cont _)] at h
  exact (Finset.sum_congr rfl (fun _ _ => mul_comm _ _)).trans h.symm

theorem prob_exp (x : Ω) (w : T → ℝ) :
    ∑ b, (group ν hF hl).prob b x * Real.exp (∑ t, w t * direction (b t)) ≤
      Real.exp (∑ t, w t ^ 2) * Real.exp (∑ t, w t * (l * F t x)) := by
  let p (t : T) (a : Bool) := chance (l * F t x) a * Real.exp (w t * direction a)
  have he (b : T → Bool) :
      (group ν hF hl).prob b x * Real.exp (∑ t, w t * direction (b t)) = ∏ t, p t (b t) := by
    unfold p
    rw [Finset.prod_mul_distrib, Real.exp_sum]
    rfl
  simp only [he]
  rw [← Fintype.prod_sum p]
  have hp (t : T) : 0 ≤ ∑ a, p t a :=
    Finset.sum_nonneg fun a _ => mul_nonneg
      (le_trans (by norm_num) (chance_ge (hl t x) a)) (Real.exp_pos _).le
  refine (Finset.prod_le_prod₀ (fun t _ => hp t) fun t _ => chance_exp (hl t x) (w t)).trans_eq ?_
  rw [← Real.exp_sum, Finset.sum_add_distrib, add_comm, Real.exp_add]

theorem mass_exp (w : T → ℝ) :
    ∑ b, (group ν hF hl).mass ν b * Real.exp (∑ t, w t * direction (b t)) ≤
      Real.exp (∑ t, w t ^ 2) * ν (fun x => Real.exp (∑ t, w t * (l * F t x))) := by
  let C := group ν hF hl
  let d (b : T → Bool) := Real.exp (∑ t, w t * direction (b t))
  have hi (b : T → Bool) : Continuous fun x => d b * C.prob b x := (C.cont _).const_mul _
  have hc : Continuous fun x => Real.exp (∑ t, w t * (l * F t x)) :=
    (continuous_finsetSum _ fun t _ => ((hF t).const_mul _).const_mul _).rexp
  have he : ∑ b, C.mass ν b * d b = ν (fun x => ∑ b, d b * C.prob b x) := by
    rw [ν.sum Finset.univ hi]
    exact Finset.sum_congr rfl fun b _ => (mul_comm _ _).trans (ν.mul _ (C.cont b)).symm
  rw [← ν.mul _ hc, he]
  refine ν.mono (continuous_finsetSum _ fun b _ => hi b) (hc.const_mul _) fun x => ?_
  simp only [mul_comm (d _)]
  exact prob_exp ν hF hl x w

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Information
end
