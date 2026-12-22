module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Sector.Primitive

/-! Select the partner of the active positive label uniformly. Pairing to
a negative external label finishes this chain. Pairing to an arrow removes
one copy of that arrow and moves the active label to its head. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Sector

open StatisticalMechanics.PhaseDiagram XY XY.Current

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (g : Graph I E)

/-- The contribution of a single specified pairing choice at the active site. -/
def share (q : I → ℝ) (p n : I → ℕ) (a : I) (m : Arrow E → ℕ) : ℝ :=
  term g q (p + Pi.single a 1) n m / choices g n m a

theorem term_of_no_choice (q : I → ℝ) (p n : I → ℕ) (a : I) (m : Arrow E → ℕ)
    (h : choices g n m a = 0) :
    term g q (p + Pi.single a 1) n m = 0 := by
  unfold term sector
  split
  · rename_i he
    have hb := congrFun ((balanced_iff g _ _ _).mp he) a
    change (_ : I → ℕ) a = choices g n m a at hb
    rw [h] at hb
    simp only [Pi.add_apply,Pi.single_eq_same] at hb
    omega
  · rw [zero_mul]

theorem allocate (q : I → ℝ) (p n : I → ℕ) (a : I) (m : Arrow E → ℕ) :
    term g q (p + Pi.single a 1) n m =
      (n a : ℝ) * share g q p n a m +
        ∑ d with g.tail d = a, (m d : ℝ) * share g q p n a m := by
  rw [← Finset.sum_mul,← add_mul,← Nat.cast_sum,← Nat.cast_add]
  change _ = (choices g n m a : ℝ) * _
  by_cases h : choices g n m a = 0
  · rw [term_of_no_choice g q p n a m h,h,Nat.cast_zero,zero_mul]
  · rw [share,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr h)]

theorem add_leg (q : I → ℝ) (p n : I → ℕ) (a : I) (m : Arrow E → ℕ) :
    term g q (p + Pi.single a 1) (n + Pi.single a 1) m =
      term g q p n m * q a := by
  have he : choices g (n + Pi.single a 1) m = choices g n m + Pi.single a 1 := by
    rw [choices,choices,add_right_comm]
  rw [term,term,monomial_mul,monomial_mul,mul_div_mul_right_eq_div,he,ratePower_add,
    ratePower_single,mul_assoc]

omit [Fintype I] in
theorem restore_single {n : I → ℕ} {a : I} (h : n a ≠ 0) :
    n - Pi.single a 1 + Pi.single a 1 = n := by
  funext i
  apply Nat.sub_add_cancel
  by_cases he : i = a
  · subst i
    rw [Pi.single_eq_same]
    exact Nat.one_le_iff_ne_zero.mpr h
  · rw [Pi.single_eq_of_ne he]
    exact Nat.zero_le _

theorem hasSum_stop {q : I → ℝ} (hq : 0 ≤ q) (p n : I → ℕ) (a : I) :
    HasSum (fun m => (n a : ℝ) * share g q p n a m)
      ((n a : ℝ) * ∫ t in (0 : ℝ)..q a,
        tagged g (Function.update q a t) p (n - Pi.single a 1)) := by
  refine ((hasSum_integral_term g hq p (n - Pi.single a 1) a).mul_left (n a : ℝ)).congr_fun ?_
  intro m
  by_cases h : n a = 0
  · rw [h,Nat.cast_zero,zero_mul,zero_mul]
  · have hs (k : I → ℕ) :
        share g q p (k + Pi.single a 1) a m =
          term g q p k m * q a / ((choices g k m a : ℝ) + 1) := by
      rw [share,add_leg,choices,choices,add_right_comm k,Pi.add_apply,Pi.single_eq_same,
        Nat.cast_add,Nat.cast_one]
    have he := hs (n - Pi.single a 1)
    rw [restore_single h] at he
    rw [he]

section Arrow

variable [DecidableEq E]

theorem remove_arrow (q : I → ℝ) (p n : I → ℕ) (d : Arrow E) (m : Arrow E → ℕ) :
    ((m + Pi.single d 1 : Arrow E → ℕ) d : ℝ) *
        term g q (p + Pi.single (g.tail d) 1) n (m + Pi.single d 1) =
      rate g.coupling d * term g q (p + Pi.single (g.head d) 1) n m * q (g.tail d) := by
  have he : choices g n (m + Pi.single d 1) = choices g n m + Pi.single (g.tail d) 1 := by
    rw [choices,choices,tally_add_single,add_assoc]
  have hc : (monomial evaluation (p + Pi.single (g.tail d) 1) / monomial evaluation n) *
      monomial (direction g.charge) (Pi.single d 1) =
        monomial evaluation (p + Pi.single (g.head d) 1) / monomial evaluation n := by
    simp only [monomial_mul,monomial_single,pow_one,g.direction_eq]
    rw [div_mul_div_comm,mul_right_comm (monomial evaluation p),mul_div_mul_right_eq_div]
  have hl := lower_sector (direction g.charge) (rate g.coupling)
    (monomial evaluation (p + Pi.single (g.tail d) 1) / monomial evaluation n) m (Pi.single d 1)
  rw [falling_single,ratePower_single,hc] at hl
  rw [term,term,← mul_assoc,hl,he,ratePower_add,ratePower_single]
  ring

theorem share_arrow (q : I → ℝ) (p n : I → ℕ) (d : Arrow E) (m : Arrow E → ℕ) :
    ((m + Pi.single d 1 : Arrow E → ℕ) d : ℝ) * share g q p n (g.tail d) (m + Pi.single d 1) =
      rate g.coupling d * (term g q (p + Pi.single (g.head d) 1) n m * q (g.tail d) /
        ((choices g n m (g.tail d) : ℝ) + 1)) := by
  have he : choices g n (m + Pi.single d 1) = choices g n m + Pi.single (g.tail d) 1 := by
    rw [choices,choices,tally_add_single,add_assoc]
  rw [share,← mul_div_assoc,remove_arrow,he,Pi.add_apply,Pi.single_eq_same,Nat.cast_add,
    Nat.cast_one,mul_assoc,← mul_div_assoc]

end Arrow

theorem hasSum_arrow {q : I → ℝ} (hq : 0 ≤ q) (p n : I → ℕ)
    (a : I) (d : Arrow E) (hd : g.tail d = a) :
    HasSum (fun m => (m d : ℝ) * share g q p n a m)
      (rate g.coupling d * ∫ t in (0 : ℝ)..q a,
        tagged g (Function.update q a t) (p + Pi.single (g.head d) 1) n) := by
  classical
  subst a
  let add : (Arrow E → ℕ) → (Arrow E → ℕ) := fun m => m + Pi.single d 1
  have hi : Function.Injective add := fun _ _ h => add_right_cancel h
  apply (hi.hasSum_iff ?_).mp
  · refine ((hasSum_integral_term g hq (p + Pi.single (g.head d) 1) n (g.tail d)).mul_left _).congr_fun ?_
    exact share_arrow g q p n d
  · intro m hm
    have hz : m d = 0 := by
      by_contra h
      exact hm ⟨m - Pi.single d 1,restore_single h⟩
    rw [hz,Nat.cast_zero,zero_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Sector
end
