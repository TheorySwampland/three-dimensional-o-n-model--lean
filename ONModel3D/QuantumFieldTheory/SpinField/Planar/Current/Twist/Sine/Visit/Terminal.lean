module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Sine.Visit.Step

/-! At the terminal step all small windows have been accounted for.
The cost associated with an endpoint is quadratic in the final count.
The remaining cubic cost is absorbed by the small first-entry error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Sine.Visit

open StatisticalMechanics Susceptibility.Average Transfer
open NonGaussian.Bridge.Sector (update_nonneg update_le)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]

structure Cover (B S : V → Finset V) (κ d : ℝ) : Prop where
  inside : ∀ z, B z ⊆ S z
  single : ∀ y, number S {y} ≤ d
  many : ∀ P, number S P ≤ κ * number B P

def cube (B : V → Finset V) : Reward V := fun T _ => number B T ^ 3

variable {B S : V → Finset V} {C δ κ d : ℝ}

theorem Cover.total (hc : Cover B S κ d) (hC : 0 ≤ C) (T : Finset V) (y : V) :
    (∑ z ∈ reached S T, fee S C δ z T y) ≤ C * d + number S T * δ := by
  simp only [fee_apply,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ hC) le_rfl
  let F := fun z => if y ∈ S z then (1:ℝ) else 0
  have he : (∑ z, F z) = number S {y} := by
    simp [number,reached,F]
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (f := F) (fun _ _ _ => ite_nonneg zero_le_one le_rfl)).trans (he.trans_le (hc.single y))

theorem Cover.seen (hc : Cover B S κ d) (T : Finset V) (y : V) :
    (∑ z ∈ reached S T, Visit.seen B z T y) = number B T := by
  have hs : reached B T ⊆ reached S T := by
    intro z hz
    obtain ⟨x,hx,he⟩ := mem_reached.mp hz
    exact mem_reached.mpr ⟨x,hx,hc.inside _ he⟩
  rw [← Finset.sum_subset (f := fun z => Visit.seen B z T y) hs (fun z _ hz => ite_eq_right hz)]
  have h : ∀ z ∈ reached B T, Visit.seen B z T y = 1 := fun _ hz => ite_eq_left hz
  rw [Finset.sum_congr rfl h,Finset.sum_const,nsmul_eq_mul,mul_one]
  rfl

theorem young {p n : ℝ} (hp : 0 ≤ p) (hn : 0 ≤ n) :
    p * n^2 ≤ n^3 / 4 + 16 * p^3 := by
  rcases le_total (4*p) n with h|h
  · linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg n),pow_nonneg hp 3]
  · linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn h 2) hp,pow_nonneg hn 3]

theorem terminal {n k : ℝ} (hn : 0 ≤ n) (hk : 0 ≤ k) (_hκ : 0 ≤ κ) (hd : 0 ≤ d)
    (hC : 0 ≤ C) (hδ : 0 ≤ δ) (hl : k ≤ κ*n) (hs : 12 * κ^3 * δ ≤ 1) :
    n^3 ≤ 2 * (n^3 - 3 * k^2 * (C*d + k*δ)) + 32 * (3*κ^2*C*d)^3 := by
  have h₁ := young (show 0 ≤ 3*κ^2*C*d by positivity) hn
  have h₂ := mul_le_mul_of_nonneg_right hs (pow_nonneg hn 3)
  have h₃ : 3 * k^2 * (C*d + k*δ) ≤ 3 * (κ*n)^2 * (C*d + κ*n*δ) := by gcongr
  linarith only [h₁,h₂,h₃]

theorem Cover.terminal_le (hc : Cover B S κ d) (hκ : 0 ≤ κ) (hd : 0 ≤ d)
    (hC : 0 ≤ C) (hδ : 0 ≤ δ) (hs : 12 * κ^3 * δ ≤ 1) :
    cube B ≤ (2:ℝ) • finalValue B S C δ + (32 * (3*κ^2*C*d)^3) • 1 := by
  intro T y
  simp only [cube,Pi.add_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one,
    finalValue,balance,hc.seen]
  refine (terminal (number_nonneg B T) (number_nonneg S T) hκ hd hC hδ (hc.many T) hs).trans ?_
  exact add_le_add (mul_le_mul_of_nonneg_left
    (sub_le_sub_left (mul_le_mul_of_nonneg_left (hc.total hC T y) (by positivity)) _)
    zero_le_two) le_rfl

theorem Cover.initial_le (hc : Cover B S κ d) (hC : 0 ≤ C) (hδ : 0 ≤ δ) (x : V) :
    balance B S C δ {x} ≤ d^3 • (1 : Reward V) := by
  intro T y
  simp only [balance,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one]
  have hn : 0 ≤ ∑ z ∈ reached S {x}, Visit.seen B z T y :=
    Finset.sum_nonneg fun _ _ => ite_nonneg zero_le_one le_rfl
  refine (sub_le_self _ (mul_nonneg (by positivity)
    (Finset.sum_nonneg fun z _ => fee_nonneg S hC hδ z T y))).trans ?_
  exact pow_le_pow_left₀ hn ((seen_le B S {x} T y).trans (hc.single x)) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Sine.Visit
end
