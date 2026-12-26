module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Budget
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Expand

/-! At a fixed box size, retain separated labels among the sufficiently small cells.
All larger cells cost at most a power of the integer parameter per label. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine

open Finset

variable {ι : Type} [DecidableEq ι] {D A T U : Finset ι} {d : ι → ℕ} {x z : ι → Site}
  {M L K θ B : ℝ} {n : ℕ}

theorem rate_sdiff (ht : T ⊆ D) :
    rate (D \ T) L d θ * rate T L d θ = rate D L d θ := prod_sdiff ht

/-- Cells small enough for a positive release layer. -/
def active (M L : ℝ) (D : Finset ι) (d : ι → ℕ) : Finset ι :=
  D.filter fun i => M ^ 40 ≤ L / d i

omit [DecidableEq ι] in
theorem active_sub (D : Finset ι) : active M L D d ⊆ D := filter_subset _ _

omit [DecidableEq ι] in
theorem active_rate [Fintype ι] (hn : 1 ≤ (n:ℝ)) (hd : ∀ i ∈ D, 1 ≤ L/d i) :
    rate (active ((n:ℝ)^20) L D d) L d (1/16000000) ≤
      (n:ℝ)^Fintype.card ι * rate D L d (1/16000000) := by
  classical
  let S := active ((n:ℝ)^20) L D d
  have h (i : ι) (hi : i ∈ D \ S) : 1 ≤ (n:ℝ) * (L/d i)^(-(1/16000000):ℝ) := by
    obtain ⟨hi,hs⟩ := mem_sdiff.mp hi
    have h1 := hd i hi
    have hn₀ := zero_lt_one.trans_le hn
    have ha : L/d i ≤ ((n:ℝ)^20)^40 := le_of_not_ge fun he =>
      hs (mem_filter.mpr ⟨hi,he⟩)
    rw [Real.rpow_neg (by linarith), ← div_eq_mul_inv,one_le_div (by positivity)]
    refine (Real.rpow_le_rpow (by linarith) ha (by norm_num : (0:ℝ) ≤ 1/16000000)).trans ?_
    rw [← pow_mul,← Real.rpow_natCast_mul hn₀.le]
    exact Real.rpow_le_self_of_one_le hn (by norm_num)
  have he : 1 ≤ (n:ℝ)^Fintype.card ι * rate (D \ S) L d (1/16000000) := by
    have h' := one_le_prod₀ h
    rw [prod_mul_distrib,prod_const] at h'
    exact h'.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hn (card_le_univ _))
      (prod_nonneg fun i hi => Real.rpow_nonneg
        (zero_le_one.trans (hd i (mem_sdiff.mp hi).1)) _))
  rw [← rate_sdiff (show S ⊆ D from active_sub _),← mul_assoc]
  exact le_mul_of_one_le_left (prod_nonneg fun i hi => Real.rpow_nonneg
    (zero_le_one.trans (hd i ((active_sub _) hi))) _) he

/-- A choice shared by a whole block of the position sum. -/
def Chosen (M L : ℝ) (x z : ι → Site) (d : ι → ℕ) (A T : Finset ι) : Prop :=
  T ⊆ A ∧ (∀ i ∈ T, Clear x z (margin M L (d i)) i) ∧
    ∀ i ∈ A \ T, ¬Clear x z (margin M L (d i)) i

theorem exists_chosen (M L : ℝ) (x z : ι → Site) (d : ι → ℕ) (A : Finset ι) :
    ∃ T, Chosen M L x z d A T := by
  classical
  let T := A.filter fun i => Clear x z (margin M L (d i)) i
  exact ⟨T,filter_subset _ _,fun _ hi => (mem_filter.mp hi).2,fun i hi h =>
    (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,h⟩)⟩

theorem Chosen.retain (ht : Chosen M L x z d (active M L D d) T)
    (hd : ∀ i ∈ D, 1 ≤ d i) (hz : ∀ i ∈ D, ∀ c, Even (z i c) ∧ |z i c| ≤ (d i:ℤ))
    (hu : U ⊆ D \ T) : Retain M L (shifted x z U) (move z T) d T := by
  have h := ht.1.trans (active_sub _)
  refine ⟨fun i hi => ⟨hd i (h hi),(mem_filter.mp (ht.1 hi)).2⟩,fun i hi c => ?_,
    fun i hi => (ht.2.1 i hi).shift (Disjoint.mono_left hu sdiff_disjoint)⟩
  simpa only [move,ite_eq_left hi] using hz i (h hi) c

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine
end
