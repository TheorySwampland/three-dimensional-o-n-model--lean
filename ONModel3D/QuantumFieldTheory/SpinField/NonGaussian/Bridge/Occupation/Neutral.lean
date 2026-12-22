module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Occupation.Law

/-! A zero-field reading vanishes unless the positive and negative
legs have the same total number. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Occupation

open Sector StatisticalMechanics.PhaseDiagram XY XY.Current

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (g : Graph I E)

private theorem tally_sum {D : Type} [Fintype D] (f : D → I) (m : D → ℕ) :
    ∑ i, tally f m i = ∑ d, m d := by
  rw [← Finset.sum_fiberwise Finset.univ f]
  rfl

theorem unbalanced {p n : I → ℕ} (h : ∑ i, p i ≠ ∑ i, n i) (q : I → ℝ) :
    base g p n q = 0 := by
  let r := monomial evaluation p / monomial evaluation n
  have hz (m : Arrow E → ℕ) : Current.sector (direction g.charge) (rate (g.weaken q)) r m = 0 := by
    refine ite_eq_right fun hm => ?_
    have he := congrArg (fun f : I → ℕ => ∑ i, f i) ((balanced_iff g p n m).mp hm)
    simp only [Pi.add_apply,Finset.sum_add_distrib,tally_sum] at he
    exact h (Nat.add_right_cancel he)
  have he := (hasSum_coefficient g.charge (g.weaken q) r).tsum_eq
  simp only [hz,tsum_zero] at he
  change tagged g q p n = _
  rw [tagged,← show 0 = coefficient g.charge (g.weaken q)
    (monomial evaluation p / monomial evaluation n) from he,mul_zero]

@[simp] theorem sum_unit (x : I) : ∑ i, unit x i = 1 := by
  rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ _),unit,Pi.single_eq_same]
  exact fun i _ hi => Pi.single_eq_of_ne hi _

@[simp] theorem sum_double (x : I) : ∑ i, double x i = 2 := by
  simp [double,Finset.sum_add_distrib]

theorem one_mark (x : I) {q : I → ℝ} (hq : 0 ≤ q) :
    marked g [x] 0 0 q = (1-q x) * vacuum g q := by
  rw [marked_cons g hq,marked,zero_add,
    unbalanced g (p := double x) (n := 0) (by simp),
    unbalanced g (p := 0) (n := double x) (by simp)]
  change (1 - q x) * tagged g q 0 0 + _ = _
  rw [tagged_zero]
  ring

theorem one_moment (a b x : I) : moment g a b [x] = pairSource g 1 a b x / 2 := by
  have he (p n : I → ℕ) : marked g [x] p n 1 =
      (base g (p+double x) n 1 + base g p (n+double x) 1) / 2 := by
    rw [marked_cons g zero_le_one,marked,Pi.one_apply,sub_self,zero_mul,zero_add]
  simp only [moment,active,ContinuousMap.add_apply,he,zero_add]
  rw [unbalanced g (p := unit b + unit a + double x) (n := 0)
      (by simp [Finset.sum_add_distrib]),
    unbalanced g (p := unit b + double x) (n := unit a) (by simp [Finset.sum_add_distrib]),
    unbalanced g (p := unit b) (n := unit a + double x) (by simp [Finset.sum_add_distrib]),
    zero_add,zero_add,zero_div,add_zero]
  exact congrArg (· / 2) (tagged_pair g zero_le_one a b x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Occupation
