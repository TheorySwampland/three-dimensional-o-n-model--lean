module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Line

/-! Integer boxes after replacing one coordinate at each label in a directed cut. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine

open Finset

variable {ι : Type} [Fintype ι] {X : Finset (ι → Site)} {K L : ℝ}
  {x y z o : ι → Site} {b : ι → Fin 3 → ℝ}

def interval (u : ℝ) : Finset ℤ := Icc (- (⌊u⌋₊ : ℤ)) (⌊u⌋₊ : ℤ)

theorem mem_interval {v : ℤ} {u : ℝ} (h : |(v:ℝ)| ≤ u) : v ∈ interval u := by
  have hv : ((|v|.toNat):ℝ) ≤ u := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (abs_nonneg _), Int.cast_abs]
    exact h
  rw [interval,mem_Icc,← abs_le]
  simpa only [Int.toNat_of_nonneg (abs_nonneg _)] using Int.ofNat_le.mpr (Nat.le_floor hv)

theorem interval_card {u : ℝ} (hu : 1 ≤ u) : (#(interval u):ℝ) ≤ 3*u := by
  have h : #(interval u) = 2*⌊u⌋₊+1 := by rw [interval,Int.card_Icc]; omega
  rw [h]; push_cast
  linarith [Nat.floor_le (zero_le_one.trans hu)]

/-- Volume bound for an injective family of integer coordinates. -/
theorem integer_volume (F : (ι → Site) → ι → Site) (hi : Function.Injective F)
    (hb : ∀ i c, 1 ≤ b i c) (hF : ∀ x ∈ X, ∀ i c, |(F x i c:ℝ)| ≤ b i c) :
    (#X:ℝ) ≤ ∏ i, ∏ c, 3 * b i c := by
  classical
  let V := Fintype.piFinset fun i => Fintype.piFinset fun c => interval (b i c)
  have h : #X ≤ #V := card_le_card_of_injOn F (fun x hx =>
    Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mpr fun c =>
      mem_interval (hF x hx i c)) hi.injOn
  refine (Nat.cast_le.mpr h).trans ?_
  simp only [V,Fintype.card_piFinset,Nat.cast_prod]
  refine prod_le_prod₀ (fun _ _ => prod_nonneg fun _ _ => Nat.cast_nonneg _) fun i _ =>
    prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun c _ => interval_card (hb i c)

variable [DecidableEq ι] {S : Finset ι} {t : ι → Line ι}

def transform (S : Finset ι) (t : ι → Line ι) (z o x : ι → Site) (i : ι) (c : Fin 3) : ℤ :=
  if i ∈ S ∧ c = (t i).lead then (t i).coord x z i else x i c - o i c

omit [Fintype ι] in
theorem transform_inj (ht : ∀ i ∈ S, (t i).1 ∉ S) (z o : ι → Site) :
    Function.Injective (transform S t z o) := by
  intro x y he
  have same (i : ι) (c : Fin 3) (h : ¬(i ∈ S ∧ c = (t i).lead)) : x i c = y i c := by
    have h₀ := congrFun (congrFun he i) c
    simpa only [transform,ite_eq_right h,sub_left_inj] using h₀
  funext i
  by_cases h : i ∈ S
  · refine (t i).coord_inj (z := z) ?_ (funext fun c => same _ c fun h' => ht i h h'.1)
      (fun c hc => same i c fun h' => hc h'.2)
    have h₀ := congrFun (congrFun he i) (t i).lead
    simpa only [transform, h, and_self, ↓reduceIte] using h₀
  exact funext fun c => same i c fun h' => h h'.1

/-- One affine constraint with width `u i` replaces the corresponding free coordinate. -/
theorem slice_volume {u : ι → ℝ} (hK : 1 ≤ K) (hu : ∀ i ∈ S, 1 ≤ u i)
    (ht : ∀ i ∈ S, (t i).1 ∉ S)
    (hx : ∀ x ∈ X, ∀ i c, |(x i c:ℝ) - o i c| ≤ K)
    (hf : ∀ x ∈ X, ∀ i ∈ S, |((t i).coord x z i:ℝ)| ≤ u i) :
    (#X:ℝ) ≤ ∏ i, ((3*K)^2 * (3 * if i ∈ S then u i else K)) := by
  let B (i : ι) (c : Fin 3) := if i ∈ S ∧ c = (t i).lead then u i else K
  have hB (i : ι) (c : Fin 3) : 1 ≤ B i c := by
    unfold B; split
    · rename_i h; exact hu i h.1
    exact hK
  refine (integer_volume _ (transform_inj ht z o) hB fun x hx' i c => ?_).trans_eq ?_
  · unfold B transform
    split
    · rename_i h; exact hf x hx' i h.1
    rw [Int.cast_sub]
    exact hx x hx' i c
  refine prod_congr rfl fun i _ => ?_
  rw [← mul_prod_erase _ _ (mem_univ (t i).lead)]
  have e : ∏ c ∈ univ.erase (t i).lead, (3 * B i c) = (3*K)^2 := by
    rw [prod_congr rfl (g := fun _ => 3*K) (fun c hc => by
      simp [B,(mem_erase.mp hc).1]), prod_const, card_erase_of_mem (mem_univ _),
      card_univ,Fintype.card_fin]
  rw [e,mul_comm]
  simp [B]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine
end
