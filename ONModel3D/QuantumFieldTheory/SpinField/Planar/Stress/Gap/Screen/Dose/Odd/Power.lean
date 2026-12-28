module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Dose.Odd.Extract
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Dose.Odd.Order

/-!
# Positive powers with one profile

The whole set of remaining legs is compared with longitudinal
legs having the same nonnegative profile.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Dose.Odd

open StatisticalMechanics Stiffness FixedCenter.Large.Wick
open MeasureTheory Filter
open scoped Topology InnerProductSpace

open Predict (continuous_shell vacuum_nonneg)
open Positive.Plane (field)

variable {V ι : Type} [Fintype V] {J : V → V → ℝ} {h g : V → SpinSpace 2}
    {q : V → ℝ}

def power (J : V → V → ℝ) (g : V → SpinSpace 2) (q : V → ℝ) (n : ℕ) :=
  Predict.shell J g fun z => (leg 0 q z)^n

theorem continuous_power (n : ℕ) : Continuous (power J g q n) :=
  continuous_shell ((continuous_leg ..).pow n)

theorem moment_power (J : V → V → ℝ) (g : V → SpinSpace 2) (q : V → ℝ) (s : Finset ι) :
    moment J g (fun _ => 0) (fun _ => q) s = power J g q s.card := by
  unfold moment word power
  simp only [Finset.prod_const]

theorem power_zero : power J g q 0 = Predict.vacuum J g := by
  simp only [power, pow_zero, Predict.vacuum]

variable [DecidableEq V]

theorem successor (hJ : ∀ i j, J i j = J j i) (n : ℕ) (r : V → ℝ) :
    power J g q (n+1) r =
      bridge J q (fun i => g i 0) (power J g q n) r +
      n * bridge J q q (power J g q (n-1)) r := by
  have he := extract (h := g) hJ (fun _ => 0) (fun _ => q) (show n ∉ Finset.range n from Finset.notMem_range_self) r
  simp only [moment_power, Finset.card_insert_of_notMem (show n ∉ Finset.range n from Finset.notMem_range_self),
    Finset.card_range] at he
  rw [he]
  congr 1
  have hh (j : ℕ) (hj : j ∈ Finset.range n) :
      ((Finset.range n).erase j).card = n-1 := by
    rw [Finset.card_erase_of_mem hj, Finset.card_range]
  have hm (j) (hj : j ∈ Finset.range n) :
      bridge J q (partner (fun _ => 0) (fun _ => q) 0 j)
        (power J g q ((Finset.range n).erase j).card) r =
      bridge J q q (power J g q (n-1)) r := by
    rw [hh j hj]
    rfl
  rw [Finset.sum_congr rfl hm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem power_nonneg (hJ : ∀ i j, J i j = J j i) (hn : ∀ i j, 0 ≤ J i j)
    (hq : 0 ≤ q) (hg : ∀ i, 0 ≤ g i 0) (n : ℕ) (r : V → ℝ) :
    0 ≤ power J g q n r := by
  induction n using Nat.strong_induction_on generalizing r with
  | ind n ih =>
    cases n with
    | zero =>
      rw [power_zero]
      exact Predict.vacuum_nonneg r
    | succ n =>
      rw [successor hJ]
      exact add_nonneg (bridge_nonneg hn hq hg (ih n (by omega)) r)
        (mul_nonneg (Nat.cast_nonneg n) (bridge_nonneg hn hq hq (ih (n-1) (by omega)) r))

theorem charge_pair (hJ : ∀ i j, J i j = J j i) (hn : ∀ i j, 0 ≤ J i j)
    (hq : 0 ≤ q) (hg : ∀ i, 0 ≤ g i 0) (n : ℕ) (r : V → ℝ) :
    bridge J q q (fun t => n * power J g q (n-1) t) r ≤ power J g q (n+1) r := by
  rw [bridge_const _ _ _ _ (continuous_power _), successor hJ]
  exact le_add_of_nonneg_left (bridge_nonneg hn hq hg (power_nonneg hJ hn hq hg n) r)

variable [DecidableEq ι] {k : ι → Fin (2 : ℕ+)} {p : ι → V → ℝ}

omit [Fintype V] [DecidableEq V] [DecidableEq ι] in
theorem abs_partner (k : ι → Fin (2 : ℕ+)) (hp : ∀ j x, |p j x| ≤ q x)
    (a : Fin (2 : ℕ+)) (j : ι) (x : V) : |partner k p a j x| ≤ q x := by
  unfold partner
  split
  · exact hp j x
  · rw [abs_zero]
    exact (abs_nonneg _).trans (hp j x)

omit [DecidableEq ι] in
theorem sum_abs_bound (s : Finset ι) {f : ι → ℝ} {A : ℝ} (h : ∀ j ∈ s, |f j| ≤ A) :
    |∑ j ∈ s, f j| ≤ s.card * A := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum h

theorem majorize (hJ : ∀ i j, J i j = J j i) (hn : ∀ i j, 0 ≤ J i j)
    (hg : ∀ i a, |h i a| ≤ g i 0) (hv : ∀ t, Predict.vacuum J h t ≤ Predict.vacuum J g t)
    (hp : ∀ j x, |p j x| ≤ q x) (k : ι → Fin (2 : ℕ+)) (s : Finset ι) (r : V → ℝ) :
    |moment J h k p s r| ≤ power J g q s.card r := by
  induction s using Finset.strongInductionOn generalizing r with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | ⟨j,hj⟩
    · rw [Finset.card_empty, power_zero]
      have he : moment J h k p ∅ = Predict.vacuum J h := by
        unfold moment word Predict.vacuum
        simp only [Finset.prod_empty]
      rw [he, abs_of_nonneg (Predict.vacuum_nonneg _)]
      exact hv _
    let t := s.erase j
    have hsub : t ⊂ s := Finset.erase_ssubset hj
    have he : s = insert j t := (Finset.insert_erase hj).symm
    have ht : j ∉ t := Finset.notMem_erase j s
    rw [he, extract hJ k p ht, Finset.card_insert_of_notMem ht, successor hJ]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · exact bridge_abs_le hn (hp j) (fun x => hg x (k j))
        (continuous_moment k p t) (continuous_power _) (ih t hsub) r
    refine sum_abs_bound t fun i hi => ?_
    rw [← Finset.card_erase_of_mem hi]
    exact bridge_abs_le hn (hp j) (abs_partner k hp (k j) i)
      (continuous_moment k p _) (continuous_power _) (ih _ (Finset.ssubset_of_subset_of_ssubset (Finset.erase_subset i t) hsub)) r

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Dose.Odd
end
