module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum.Jump

/-! Restrictions of periodic functions to a cube. Translating a restriction
costs the average difference of the function and one layer of the cube for
every step, center/frequency.md, lines 80–86. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum

open Angle (cube core)

variable {P m d : ℕ} {F G : Site → ℝ}

/-- The restriction to a finite set of the function seen from `x`. -/
def window (B : Finset Site) (F : Site → ℝ) (x : Site) : Site →₀ ℝ :=
  Finsupp.indicator B fun y _ => F (x + y)

theorem window_apply (B : Finset Site) (F : Site → ℝ) (x y : Site) :
    window B F x y = if y ∈ B then F (x + y) else 0 := by
  classical
  rw [window,Finsupp.indicator_apply]
  split_ifs <;> rfl

theorem energy_eq_sum {X : Type*} (f : X →₀ ℝ) {S : Finset X} (h : f.support ⊆ S) :
    energy f = ∑ x ∈ S, f x^2 :=
  Finset.sum_subset h fun x _ hx => by
    change f x^2 = 0
    rw [Finsupp.notMem_support_iff.mp hx,sq,zero_mul]

theorem window_support (B : Finset Site) (F : Site → ℝ) (x : Site) :
    (window B F x).support ⊆ B := fun y hy => by
  by_contra h
  exact Finsupp.mem_support_iff.mp hy (by rw [window_apply,ite_eq_right h])

theorem energy_window (B : Finset Site) (F : Site → ℝ) (x : Site) :
    energy (window B F x) = ∑ y ∈ B, F (x + y)^2 := by
  rw [energy_eq_sum _ (window_support B F x)]
  exact Finset.sum_congr rfl fun y hy => by rw [window_apply,ite_eq_left hy]

/-- The points which leave a set under a translation. -/
def leaves (B : Finset Site) (z : Site) : Finset Site := B.filter fun y => y + z ∉ B

theorem energy_move_sub_le (hF : ∀ x, |F x| ≤ 1) (hG : ∀ x, |G x| ≤ 1) (B : Finset Site)
    (x z : Site) : energy (move z (window B F x) - window B G x) ≤
      ∑ y ∈ B, (F (x + y + z) - G (x + y))^2 + (leaves B z).card + (leaves B (-z)).card := by
  classical
  let f := move z (window B F x) - window B G x
  let E := (leaves B (-z)).image fun y => y - z
  have hsq {a : ℝ} (ha : |a| ≤ 1) : a^2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg a) ha
  have hv (y : Site) : f y = (if y + z ∈ B then F (x + (y + z)) else 0) -
      if y ∈ B then G (x + y) else 0 := by
    rw [Finsupp.sub_apply,move_apply,window_apply,window_apply]
  have hs : f.support ⊆ B ∪ E := by
    intro y hy
    rw [Finsupp.mem_support_iff,hv] at hy
    rw [Finset.mem_union]
    by_cases h : y ∈ B
    · exact Or.inl h
    · refine Or.inr (Finset.mem_image.mpr ⟨y + z,?_,add_sub_cancel_right y z⟩)
      have h' : y + z ∈ B := by
        by_contra h'
        exact hy (by rw [ite_eq_right h,ite_eq_right h',sub_zero])
      exact Finset.mem_filter.mpr ⟨h',by rwa [add_neg_cancel_right]⟩
  have hu : ∑ y ∈ B ∪ E, f y^2 ≤ ∑ y ∈ B, f y^2 + ∑ y ∈ E, f y^2 := by
    rw [← Finset.sum_union_inter]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have h1 : ∑ y ∈ B, f y^2 ≤ ∑ y ∈ B, (F (x + y + z) - G (x + y))^2 + (leaves B z).card := by
    have hp (y : Site) (hy : y ∈ B) : f y^2 ≤ (F (x + y + z) - G (x + y))^2 +
        if y + z ∉ B then 1 else 0 := by
      rw [hv,ite_eq_left hy,← add_assoc]
      by_cases h : y + z ∈ B
      · rw [ite_eq_left h,ite_eq_right (not_not.mpr h),add_zero]
      · rw [ite_eq_right h,ite_eq_left h,zero_sub,neg_sq]
        linarith only [hsq (hG (x + y)),sq_nonneg (F (x + y + z) - G (x + y))]
    refine (Finset.sum_le_sum hp).trans_eq ?_
    rw [Finset.sum_add_distrib,Finset.sum_boole]
    rfl
  have h2 : ∑ y ∈ E, f y^2 ≤ (leaves B (-z)).card := by
    have hp (y : Site) (hy : y ∈ E) : f y^2 ≤ 1 := by
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hu
      rw [hv,sub_add_cancel,ite_eq_left h1,ite_eq_right (by rwa [sub_eq_add_neg]),sub_zero]
      exact hsq (hF _)
    refine (Finset.sum_le_card_nsmul _ _ _ hp).trans ?_
    rw [nsmul_eq_mul,mul_one]
    exact_mod_cast Finset.card_image_le
  rw [energy_eq_sum _ hs]
  linarith only [hu,h1,h2]

/-- The side of the inner cube. -/
def width (m d : ℕ) : ℕ := m - 2 * d

theorem card_core (m d : ℕ) : (core m d).card = (width m d)^3 := by
  have h : ((m : ℤ) - d - d).toNat = m - 2 * d := by omega
  simp [core,width,h]

/-- At most one layer leaves the cube for every step along an axis. -/
theorem card_leaves_le (m d : ℕ) (k : Fin 3) (c : ℕ) :
    (leaves (core m d) (Pi.single k (c : ℤ))).card ≤ c * (width m d)^2 ∧
      (leaves (core m d) (-Pi.single k (c : ℤ))).card ≤ c * (width m d)^2 := by
  have h : ((m : ℤ) - d - d).toNat = m - 2 * d := by omega
  have hc (I : Finset ℤ) (hI : I.card = c) :
      (Fintype.piFinset fun l : Fin 3 => if l = k then I else
        Finset.Ico (d : ℤ) ((m : ℤ) - d)).card = c * (width m d)^2 := by
    rw [Fintype.card_piFinset,← Finset.mul_prod_erase _ _ (Finset.mem_univ k),ite_eq_left rfl,hI]
    congr 1
    rw [Finset.prod_congr rfl fun l hl => by rw [ite_eq_right (Finset.ne_of_mem_erase hl)],
      Finset.prod_const,Finset.card_erase_of_mem (Finset.mem_univ k),Int.card_Ico,h]
    rfl
  constructor
  · rw [← hc (Finset.Ico ((m : ℤ) - d - c) ((m : ℤ) - d)) (by rw [Int.card_Ico]; omega)]
    refine Finset.card_le_card fun y hy => Fintype.mem_piFinset.mpr fun l => ?_
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hy
    rw [Angle.mem_core] at h1
    split_ifs with hl
    · subst hl
      rw [Finset.mem_Ico]
      refine ⟨?_,(h1 l).2⟩
      by_contra h3
      refine h2 (Angle.mem_core.mpr fun i => ?_)
      have h4 := h1 i
      by_cases hi : i = l
      · subst hi
        rw [Pi.add_apply,Pi.single_eq_same]
        omega
      · rw [Pi.add_apply,Pi.single_eq_of_ne hi]
        omega
    · exact Finset.mem_Ico.mpr (h1 l)
  · rw [← hc (Finset.Ico (d : ℤ) (d + c)) (by rw [Int.card_Ico]; omega)]
    refine Finset.card_le_card fun y hy => Fintype.mem_piFinset.mpr fun l => ?_
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hy
    rw [Angle.mem_core] at h1
    split_ifs with hl
    · subst hl
      rw [Finset.mem_Ico]
      refine ⟨(h1 l).1,?_⟩
      by_contra h3
      refine h2 (Angle.mem_core.mpr fun i => ?_)
      have h4 := h1 i
      by_cases hi : i = l
      · subst hi
        rw [Pi.add_apply,Pi.neg_apply,Pi.single_eq_same]
        omega
      · rw [Pi.add_apply,Pi.neg_apply,Pi.single_eq_of_ne hi]
        omega
    · exact Finset.mem_Ico.mpr (h1 l)

theorem average_window (hP : 0 < P) (hF : Periodic P F) (B : Finset Site) :
    average P (fun x => ∑ y ∈ B, F (x + y)) = B.card * average P F := by
  rw [average_sum B fun y x => F (x + y),Finset.sum_congr rfl fun y _ => average_shift hP hF y,
    Finset.sum_const,nsmul_eq_mul]

theorem average_move_le (hP : 0 < P) (hF : ∀ x, |F x| ≤ 1) (hG : ∀ x, |G x| ≤ 1)
    (pF : Periodic P F) (pG : Periodic P G) (k : Fin 3) (c : ℕ) :
    average P (fun x => energy (move (Pi.single k (c : ℤ)) (window (core m d) F x) -
      window (core m d) G x)) ≤
        (width m d : ℝ)^3 * average P (fun x => (F (x + Pi.single k (c : ℤ)) - G x)^2) +
          2 * c * (width m d)^2 := by
  let z : Site := Pi.single k (c : ℤ)
  let H (x : Site) : ℝ := (F (x + z) - G x)^2
  have hH : Periodic P H := fun x u => by
    have h := pF.shift z x u
    simp only [H] at h ⊢
    rw [pG,h]
  have h1 := card_leaves_le m d k c
  have h2 : ((leaves (core m d) z).card : ℝ) ≤ c * (width m d)^2 := by exact_mod_cast h1.1
  have h3 : ((leaves (core m d) (-z)).card : ℝ) ≤ c * (width m d)^2 := by exact_mod_cast h1.2
  refine (average_mono (G := fun x => (∑ y ∈ core m d, H (x + y)) + 2 * c * (width m d)^2)
    fun x => ?_).trans_eq ?_
  · have h := energy_move_sub_le hF hG (core m d) x z
    change _ ≤ (∑ y ∈ core m d, (F (x + y + z) - G (x + y))^2) + _
    linarith only [h,h2,h3]
  · rw [average_add,average_window hP hH,average_const hP,card_core]
    push_cast
    rfl

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum
end
