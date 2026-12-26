module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap.Block

/-! The logarithm of the means of the Appell tables. A difference of products
always contains an increment, even in the terms with a change of mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap

open Finset

open Table.Partition (Family part loga card_partition_le)

theorem prod_sub {ι : Type} [Fintype ι] [DecidableEq ι] (f g : ι → ℝ) :
    (∏ i, f i) - ∏ i, g i = ∑ D ∈ (univ : Finset (Finset ι)).erase ∅,
      ∏ i, if i ∈ D then (f i - g i) else g i := by
  have h := Fintype.prod_add (fun i => f i - g i) g
  simp only [sub_add_cancel] at h
  rw [h,← sum_erase_add _ _ (mem_univ (∅ : Finset ι))]
  simp only [prod_empty,compl_empty,one_mul,add_sub_cancel_right]
  refine sum_congr rfl fun D _ => ?_
  rw [prod_ite]
  have he : (univ.filter fun i => i ∈ D) = D := by ext; simp
  have he' : (univ.filter fun i => i ∉ D) = Dᶜ := by ext; simp
  rw [he,he']

variable {r : ℕ} {B : Finset (Fin r)} {V W : Type} [Fintype V] [DecidableEq V]
    {e : Fin r} {u a d : ℝ} {X Y : W → Family (Fin r) V}

theorem cost_prod (ha : 1 ≤ a) (hd : 0 ≤ d) (hd' : d ≤ 1) (hB : #B ≤ 3)
    (π : Finpartition B) {D : Finset π.parts} (hD : D.Nonempty) :
    (∏ C : π.parts, if C ∈ D then d else a) ≤ d * a^3 := by
  have h₀ := zero_le_one.trans ha
  obtain ⟨C,hC⟩ := hD
  rw [← mul_prod_erase _ _ (mem_univ C),ite_eq_left hC]
  refine mul_le_mul_of_nonneg_left ?_ hd
  refine (prod_le_prod₀ (g := fun _ => a) (fun i _ => ?_) (fun i _ => ?_)).trans ?_
  · split_ifs <;> assumption
  · split_ifs
    · exact hd'.trans ha
    exact le_rfl
  rw [prod_const]
  refine pow_le_pow_right₀ ha (card_erase_le.trans ?_)
  rw [card_univ,Fintype.card_coe]
  exact π.card_parts_le_card.trans hB

theorem Major.part_sub (ha : 1 ≤ a) (hd : 0 ≤ d) (hd' : d ≤ 1) (hu : 0 ≤ u)
    (hB : #B ≤ 3) (π : Finpartition B)
    (hy : ∀ C ∈ π.parts, Major (fun t => Y t C) (a * factor e u C))
    (hdif : ∀ C ∈ π.parts, Major (fun t x => X t C x - Y t C x) (d * factor e u C)) :
    Major (fun t (x : ↥B → V) =>
      (∏ C : π.parts, X t C.val (part π C x)) - ∏ C : π.parts, Y t C.val (part π C x))
      (8 * (d * a^3 * factor e u B)) := by
  let H : Finset (Finset π.parts) := univ.erase ∅
  let f (D : Finset π.parts) (C : π.parts) (t : W) (x : ↥C.val → V) :=
    if C ∈ D then X t C.val x - Y t C.val x else Y t C.val x
  have hpart (D) (hD : D ∈ H) : Major
      (fun t x => ∏ C : π.parts, f D C t (part π C x)) (d * a^3 * factor e u B) := by
    have h₁ (C : π.parts) : Major (f D C)
        ((if C ∈ D then d else a) * factor e u C.val) := by
      by_cases h : C ∈ D
      · simpa only [f,h,ite_true] using hdif C C.2
      simpa only [f,h,ite_false] using hy C C.2
    refine (Major.blocks π h₁).mono ?_
    rw [prod_mul_distrib]
    have h₂ := factor_prod e u 1 π
    simp only [one_pow,mul_one] at h₂
    rw [h₂]
    exact mul_le_mul_of_nonneg_right
      (cost_prod ha hd hd' hB π (ne_empty_iff_nonempty.mp (mem_erase.mp hD).1))
      (factor_nonneg _ hu _)
  have hcard : (#H:ℝ) ≤ 8 := by
    have h₁ : #H ≤ 8 := by
      unfold H
      refine card_erase_le.trans ?_
      rw [card_univ,Fintype.card_finset,Fintype.card_coe]
      exact pow_le_pow_right₀ (show (1:ℕ) ≤ 2 by decide) (π.card_parts_le_card.trans hB)
    exact_mod_cast h₁
  have h₀ := factor_nonneg e hu B
  have h := (Major.sum H (by positivity : 0 ≤ d * a^3 * factor e u B) hpart).mono
    (mul_le_mul_of_nonneg_right hcard (by positivity))
  convert h using 3 with t x
  exact prod_sub (fun C : π.parts => X t C.val (part π C x))
    (fun C : π.parts => Y t C.val (part π C x))

/-- The log coefficient of the family on a block. -/
def logBlock (X : Family (Fin r) V) (B : Finset (Fin r)) (x : ↥B → V) : ℝ :=
  loga (X.at x) B

omit [Fintype V] [DecidableEq V] in
theorem logBlock_eq (X : Family (Fin r) V) (B : Finset (Fin r)) (x : ↥B → V) :
    logBlock X B x = ∑ π : Finpartition B, (-1:ℝ) ^ (#π.parts - 1) *
      ((#π.parts - 1).factorial : ℝ) * ∏ C : π.parts, X C.val (part π C x) := by
  unfold logBlock loga
  refine sum_congr rfl fun π _ => congrArg₂ (· * ·) rfl ?_
  rw [← prod_coe_sort π.parts (X.at x)]
  exact prod_congr rfl fun C _ => Family.at_apply _ x (π.subset C.property)

theorem Major.log_sub (ha : 1 ≤ a) (hd : 0 ≤ d) (hd' : d ≤ 1) (hu : 0 ≤ u)
    (hB : #B ≤ 3)
    (hy : ∀ C ⊆ B, C.Nonempty → Major (fun t => Y t C) (a * factor e u C))
    (hdif : ∀ C ⊆ B, C.Nonempty → Major (fun t x => X t C x - Y t C x) (d * factor e u C)) :
    Major (fun t x => logBlock (X t) B x - logBlock (Y t) B x)
      (1296 * d * a^3 * factor e u B) := by
  let c (π : Finpartition B) := (-1:ℝ) ^ (#π.parts - 1) * ((#π.parts - 1).factorial : ℝ)
  have hc (π) : |c π| ≤ 6 := by
    have h₁ := π.card_parts_le_card.trans hB
    unfold c
    rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,Nat.abs_cast]
    exact_mod_cast (Nat.factorial_le (show #π.parts - 1 ≤ 3 by omega))
  have h₀ := factor_nonneg e hu B
  have hcard : (Fintype.card (Finpartition B) : ℝ) ≤ 27 := by
    have ht : (#B:ℝ) ≤ 3 := by exact_mod_cast hB
    refine (card_partition_le B).trans (?_ : (#B:ℝ)^#B ≤ 27)
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) ht _).trans ?_
    exact (pow_le_pow_right₀ (show (1:ℝ) ≤ 3 by norm_num) hB).trans (by norm_num)
  have h := Major.sum (univ : Finset (Finpartition B))
    (show 0 ≤ 6 * (8 * (d * a^3 * factor e u B)) by positivity)
    (V := fun π t x => c π * ((∏ C : π.parts, X t C.val (part π C x)) -
      ∏ C : π.parts, Y t C.val (part π C x))) fun π _ =>
      (Major.part_sub ha hd hd' hu hB π
        (fun C hC => hy C (π.subset hC) (π.nonempty_of_mem_parts hC))
        (fun C hC => hdif C (π.subset hC) (π.nonempty_of_mem_parts hC))).mul
        (f := fun _ => c π) (by norm_num) fun _ => hc π
  simp only [logBlock_eq,← sum_sub_distrib,← mul_sub]
  refine h.mono ?_
  rw [card_univ]
  refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq ?_
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap
end
