module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Interface.Screen
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report.Result

/-! The mean of two conditionally independent samples and tensors: a power of the scalar
product of two samples is a sum of products of conditional means. See
non-gaussianity/positive/prune.md (4). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen

open MeasureTheory Finset Report

section Tame

variable {Ω I J : Type} [MeasurableSpace Ω] {F G : Ω → ℝ}

theorem tame_const (c : ℝ) : Tame fun _ : Ω => c := ⟨measurable_const, |c|, fun _ => le_rfl⟩

theorem tame_add (hF : Tame F) (hG : Tame G) : Tame fun ω => F ω + G ω := by
  obtain ⟨hF, B, hB⟩ := hF
  obtain ⟨hG, C, hC⟩ := hG
  exact ⟨hF.add hG, B + C, fun ω => (abs_add_le _ _).trans (add_le_add (hB ω) (hC ω))⟩

theorem tame_sub_const (hF : Tame F) (c : ℝ) : Tame fun ω => F ω - c := by
  simpa only [sub_eq_add_neg] using tame_add hF (tame_const (-c))

theorem tame_sub (hF : Tame F) (hG : Tame G) : Tame fun ω => F ω - G ω := by
  simpa only [neg_one_mul, ← sub_eq_add_neg] using tame_add hF ((tame_const (-1)).mul hG)

theorem tame_sum (s : Finset I) {F : I → Ω → ℝ} (h : ∀ i ∈ s, Tame (F i)) :
    Tame fun ω => ∑ i ∈ s, F i ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tame_const (0:ℝ)
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact tame_add (h i (mem_insert_self i s)) (ih fun j hj => h j (mem_insert_of_mem hj))

theorem tame_prod (s : Finset I) {F : I → Ω → ℝ} (h : ∀ i ∈ s, Tame (F i)) :
    Tame fun ω => ∏ i ∈ s, F i ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tame_const (1:ℝ)
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (mem_insert_self i s)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

theorem tame_pow (hF : Tame F) (n : ℕ) : Tame fun ω => F ω ^ n := by
  simpa using tame_prod (Finset.range n) fun _ _ => hF

end Tame

variable {V Ω I J : Type} [MeasurableSpace Ω] {K l : ℕ} {P : Protocol V K} {q : V → Ω → ℝ}
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : Record K} [Fintype I] [Fintype J]

theorem inner_pow [DecidableEq J] (x y : I → ℝ) : (∑ i, x i * y i) ^ Fintype.card J =
    ∑ α : J → I, (∏ j, x (α j)) * ∏ j, y (α j) := by
  classical
  have h := Finset.prod_univ_sum (fun _ : J => (univ : Finset I)) fun _ i => x i * y i
  rw [Finset.prod_const, Finset.card_univ, Fintype.piFinset_univ] at h
  rw [h]
  exact Finset.sum_congr rfl fun α _ => Finset.prod_mul_distrib

omit [Fintype I] in
theorem tame_slot {a : Record K → Ω → ℝ} {x : I → Record K → Ω → ℝ} (ha : ∀ ξ, Tame (a ξ))
    (hx : ∀ i ξ, Tame (x i ξ)) (α : J → I) (ξ : Record K) :
    Tame fun ω => a ξ ω * ∏ j, x (α j) ξ ω :=
  (ha ξ).mul (tame_prod univ fun j _ => hx (α j) ξ)

/-- The mean over the second sample. -/
theorem cond_pow [DecidableEq J] (hq : Regular q μ) (a : ℝ) {b : Record K → Ω → ℝ} (x : I → ℝ)
    {y : I → Record K → Ω → ℝ} (hb : ∀ ξ, Tame (b ξ)) (hy : ∀ i ξ, Tame (y i ξ)) :
    P.cond q μ l (fun ξ ω => a * b ξ ω * (∑ i, x i * y i ξ ω) ^ Fintype.card J) ξ =
      ∑ α : J → I, P.cond q μ l (fun ξ ω => b ξ ω * ∏ j, y (α j) ξ ω) ξ *
        (a * ∏ j, x (α j)) := by
  have h2 : (fun ξ ω => a * b ξ ω * (∑ i, x i * y i ξ ω) ^ Fintype.card J) = fun ξ ω =>
        ∑ α : J → I, (a * ∏ j, x (α j)) * (b ξ ω * ∏ j, y (α j) ξ ω) := by
    funext ξ ω
    rw [inner_pow, Finset.mul_sum]
    exact Finset.sum_congr rfl fun α _ => by ring
  rw [h2, P.cond_sum hq _ fun α _ ξ => (tame_slot hb hy α ξ).integrable.const_mul _]
  exact Finset.sum_congr rfl fun α _ => by rw [P.cond_smul, mul_comm]

/-- The mean over the second sample is a bounded reading of the first one. -/
theorem tame_cond_pow (hq : Regular q μ) (n : ℕ) {a b : Record K → Ω → ℝ}
    {x y : I → Record K → Ω → ℝ} (ha : ∀ ξ, Tame (a ξ)) (hb : ∀ ξ, Tame (b ξ))
    (hx : ∀ i ξ, Tame (x i ξ)) (hy : ∀ i ξ, Tame (y i ξ)) (ξ₁ : Record K) :
    Tame fun ω₁ => P.cond q μ l (fun ξ₂ ω₂ => a ξ₁ ω₁ * b ξ₂ ω₂ *
      (∑ i, x i ξ₁ ω₁ * y i ξ₂ ω₂) ^ n) ξ := by
  have h (ω₁ : Ω) := cond_pow (J := Fin n) (P := P) (l := l) (ξ := ξ) hq (a ξ₁ ω₁)
    (fun i => x i ξ₁ ω₁) hb hy
  simp only [Fintype.card_fin] at h
  simp only [h]
  exact tame_sum univ fun α _ => (tame_const _).mul (tame_slot ha hx α ξ₁)

/-- A power of the scalar product of two samples. -/
theorem pair_pow [DecidableEq J] (hq : Regular q μ) {a b : Record K → Ω → ℝ}
    {x y : I → Record K → Ω → ℝ} (ha : ∀ ξ, Tame (a ξ)) (hb : ∀ ξ, Tame (b ξ))
    (hx : ∀ i ξ, Tame (x i ξ)) (hy : ∀ i ξ, Tame (y i ξ)) :
    P.pair q μ l (fun ξ₁ ω₁ ξ₂ ω₂ => a ξ₁ ω₁ * b ξ₂ ω₂ *
      (∑ i, x i ξ₁ ω₁ * y i ξ₂ ω₂) ^ Fintype.card J) ξ =
        ∑ α : J → I, P.cond q μ l (fun ξ ω => a ξ ω * ∏ j, x (α j) ξ ω) ξ *
          P.cond q μ l (fun ξ ω => b ξ ω * ∏ j, y (α j) ξ ω) ξ := by
  have h1 (ξ₁ : Record K) (ω₁ : Ω) := cond_pow (J := J) (P := P) (l := l) (ξ := ξ) hq (a ξ₁ ω₁)
    (fun i => x i ξ₁ ω₁) hb hy
  simp only [Protocol.pair, h1]
  rw [P.cond_sum hq _ fun α _ ξ => (tame_slot ha hx α ξ).integrable.const_mul _]
  exact Finset.sum_congr rfl fun α _ => by rw [P.cond_smul, mul_comm]

/-- The two samples may be exchanged. -/
theorem pair_swap (hq : Regular q μ) (n : ℕ) {a b : Record K → Ω → ℝ}
    {x y : I → Record K → Ω → ℝ} (ha : ∀ ξ, Tame (a ξ)) (hb : ∀ ξ, Tame (b ξ))
    (hx : ∀ i ξ, Tame (x i ξ)) (hy : ∀ i ξ, Tame (y i ξ)) :
    P.pair q μ l (fun ξ₁ ω₁ ξ₂ ω₂ => a ξ₁ ω₁ * b ξ₂ ω₂ *
      (∑ i, x i ξ₁ ω₁ * y i ξ₂ ω₂) ^ n) ξ = P.pair q μ l (fun ξ₁ ω₁ ξ₂ ω₂ =>
        b ξ₁ ω₁ * a ξ₂ ω₂ * (∑ i, y i ξ₁ ω₁ * x i ξ₂ ω₂) ^ n) ξ := by
  have h1 := pair_pow (J := Fin n) (P := P) (l := l) (ξ := ξ) hq ha hb hx hy
  have h2 := pair_pow (J := Fin n) (P := P) (l := l) (ξ := ξ) hq hb ha hy hx
  rw [Fintype.card_fin] at h1 h2
  rw [h1, h2]
  exact Finset.sum_congr rfl fun α _ => mul_comm _ _

theorem pair_nonneg (hq : Regular q μ) {Φ : Record K → Ω → Record K → Ω → ℝ}
    (h : ∀ ξ₁ ω₁ ξ₂ ω₂, 0 ≤ Φ ξ₁ ω₁ ξ₂ ω₂) : 0 ≤ P.pair q μ l Φ ξ :=
  P.cond_nonneg hq fun ξ₁ ω₁ => P.cond_nonneg hq (h ξ₁ ω₁)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen
end
