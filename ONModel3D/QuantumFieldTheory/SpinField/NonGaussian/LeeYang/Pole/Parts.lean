module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Bound
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.Algebra.Polynomial.BigOperators

/-! Reassemble a simple-pole expansion from its local residues. The polynomial denominator may have repeated roots and the numerator may vanish. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Pole

open Polynomial Filter
open scoped Topology
variable {p q u v : ℝ[X]} {a b : ℝ} {m n : ℕ}

def blade (p : ℝ[X]) (a : ℝ) := p /ₘ (X - C a)

def Local (p q : ℝ[X]) (a d : ℝ) :=
  (X-C a) ^ p.rootMultiplicity a ∣ q - C d * blade p a

def Resolves (p q : ℝ[X]) :=
  ∃ d : ℝ → ℝ, (∀ a ∈ p.roots.toFinset, 0 ≤ d a) ∧
    q = ∑ a ∈ p.roots.toFinset, C (d a) * blade p a

theorem mul_blade (ha : p.IsRoot a) : (X-C a) * blade p a = p :=
  mul_divByMonic_eq_iff_isRoot.mpr ha

theorem elsewhere (hp : p ≠ 0) (hb : p.IsRoot b) (hne : a ≠ b) :
    (X-C a)^p.rootMultiplicity a ∣ blade p b := by
  have he : (X-C b)*blade p b ≠ 0 := (mul_blade hb).symm ▸ hp
  have hd := rootMultiplicity_mul (x := a) he
  rw [mul_blade hb,rootMultiplicity_X_sub_C,ite_eq_right hne,zero_add] at hd
  rw [hd]
  exact pow_rootMultiplicity_dvd _ _

theorem local_sum (hp : p ≠ 0) {d : ℝ → ℝ} (h : ∀ a, p.IsRoot a → Local p q a (d a)) :
    ∀ x, (X-C x)^p.rootMultiplicity x ∣
      q - ∑ a ∈ p.roots.toFinset, C (d a) * blade p a := by
  intro x
  by_cases hx : p.IsRoot x
  · have hi := Multiset.mem_toFinset.mpr ((mem_roots hp).mpr hx)
    rw [← Finset.add_sum_erase _ _ hi,← sub_sub]
    exact dvd_sub (h x hx) (Finset.dvd_sum fun y hy =>
      dvd_mul_of_dvd_right (elsewhere hp (isRoot_of_mem_roots
        (Multiset.mem_toFinset.mp (Finset.mem_of_mem_erase hy)))
        (Ne.symm (Finset.ne_of_mem_erase hy))) _)
  rw [rootMultiplicity_eq_zero hx,pow_zero]
  exact one_dvd _

theorem divides (hs : p.Splits) (hp : p ≠ 0)
    (h : ∀ x, (X-C x)^p.rootMultiplicity x ∣ q) : p ∣ q := by
  by_cases hq : q = 0
  · rw [hq]; exact dvd_zero _
  apply hs.dvd_of_roots_le_roots hp
  rw [Multiset.le_iff_count]
  intro x
  rw [count_roots,count_roots]
  exact (le_rootMultiplicity_iff hq).mpr (h x)

theorem resolve (hs : p.Splits) (hp : p ≠ 0) (hd : q.natDegree < p.natDegree)
    (h : ∀ a, p.IsRoot a → ∃ d, 0 ≤ d ∧ Local p q a d) :
    Resolves p q := by
  classical
  choose! d hn he using h
  let R := ∑ a ∈ p.roots.toFinset, C (d a) * blade p a
  have hdiv : p ∣ q - R := divides hs hp (local_sum hp he)
  have hr : R.natDegree ≤ p.natDegree - 1 := by
    refine natDegree_sum_le_of_forall_le _ _ fun x _ => (natDegree_C_mul_le ..).trans ?_
    rw [blade,natDegree_divByMonic _ (monic_X_sub_C x),natDegree_X_sub_C]
  refine ⟨d,fun x hx => hn _ (isRoot_of_mem_roots (Multiset.mem_toFinset.mp hx)),?_⟩
  by_contra hh
  have ht := (natDegree_le_of_dvd hdiv (sub_ne_zero.mpr hh)).trans (natDegree_sub_le q R)
  omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Pole
end
