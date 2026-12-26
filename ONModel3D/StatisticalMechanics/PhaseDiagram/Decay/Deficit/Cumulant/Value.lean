module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Probe

/-! Bounds for the cumulants of the blocks of a state, and the error of the value when the
cumulant of one block changes. The number `unit` pays one label. Section 四 of
research/phase-diagram/work/deficit-merge.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant

open Finset MeasureTheory Function

variable {ι Ω 𝒰 : Type} [DecidableEq ι] {C : Finset (Option ι)} {h : ι → ℝ}

theorem mass_scale {i : ι} (hi : some i ∈ C) (x : ℝ) :
    mass (update h i (x * h i)) C = x * mass h C := by
  rw [mass, ← mul_prod_erase _ _ hi, mass, ← mul_prod_erase _ _ hi, Option.elim, Option.elim,
    update_self, mul_assoc]
  congr 2
  refine prod_congr rfl fun k hk => ?_
  cases k with
  | none => rfl
  | some k => exact update_of_ne (fun e => (mem_erase.1 hk).1 (by rw [e])) _ _

omit [DecidableEq ι] in
theorem card_le_load {m : ι → ℕ} (hm : ∀ i, 1 ≤ m i) : #C ≤ load m C := by
  rw [card_eq_sum_ones]
  refine sum_le_sum fun k _ => ?_
  cases k with
  | none => exact le_rfl
  | some k => exact hm k

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem update_factors {D : ℕ} {G : Option ι → Ω → ℝ} {H : ι → ℝ} {F : Ω → ℝ} {i : ι} {x : ℝ}
    (P : (Ω → ℝ) → Prop) (hf : (∀ k, Tame (G k)) ∧ P (G none) ∧
      ∀ j, some j ∈ C → 0 < H j ∧ Size μ D (H j) (G (some j)))
    (hF : Tame F) (hx : 0 < x) (hs : Size μ D x F) :
    (∀ k, Tame (update G (some i) F k)) ∧ P (update G (some i) F none) ∧
      ∀ j, some j ∈ C → 0 < update H i x j ∧
        Size μ D (update H i x j) (update G (some i) F (some j)) := by
  refine ⟨fun k => ?_, by rw [update_of_ne (by simp)]; exact hf.2.1, fun k hk => ?_⟩
  · by_cases e : k = some i
    · subst e; rwa [update_self]
    · rw [update_of_ne e]; exact hf.1 k
  · by_cases e : k = i
    · subst e; rw [update_self, update_self]; exact ⟨hx, hs⟩
    · rw [update_of_ne e, update_of_ne (by simpa using e)]; exact hf.2.2 k hk

omit [IsProbabilityMeasure μ] in
theorem fit_update {D : ℕ} {G : Option ι → Ω → ℝ} {H : ι → ℝ} {F : Ω → ℝ} {i : ι} {x : ℝ}
    (hf : Fit μ D G H C) (hF : Tame F) (hx : 0 < x) (hs : Size μ D x F) :
    Fit μ D (update G (some i) F) (update H i x) C :=
  update_factors (μ := μ) (C := C) (G := G) (H := H) (i := i) (fun Z => ∫ ω, Z ω ^ 2 ∂μ ≤ 1) hf hF hx hs

omit [IsProbabilityMeasure μ] in
theorem tested_update {D : ℕ} {G : Option ι → Ω → ℝ} {H : ι → ℝ} {F : Ω → ℝ} {i : ι} {x : ℝ}
    (hf : Tested μ D G H C) (hF : Tame F) (hx : 0 < x) (hs : Size μ D x F) :
    Tested μ D (update G (some i) F) (update H i x) C :=
  update_factors (μ := μ) (C := C) (G := G) (H := H) (i := i) (Pairs μ ι D) hf hF hx hs

namespace Tower

variable (S : Tower ι Ω μ)

/-- The number of factors in the moments. -/
def moments : ℕ := 2 * S.label

/-- The price of one label in the bound of a cumulant. -/
def unit : ℝ := (S.label:ℝ) ^ 2 * S.moments

variable {S}

omit [IsProbabilityMeasure μ] in
theorem Good.moments_two (hS : S.Good) : 2 ≤ S.moments := by
  have := hS.label; unfold moments; omega

omit [IsProbabilityMeasure μ] in
theorem Good.moments_one (hS : S.Good) : (1:ℝ) ≤ S.moments := by
  have := hS.moments_two; exact_mod_cast (by omega : 1 ≤ S.moments)

omit [IsProbabilityMeasure μ] in
theorem Good.unit_one (hS : S.Good) : 1 ≤ S.unit :=
  one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by exact_mod_cast hS.label)) hS.moments_one

omit [IsProbabilityMeasure μ] in
theorem Good.price_le (hS : S.Good) (hh : ∀ i, 0 < h i) (hl : #C ≤ S.label) :
    (#C : ℝ) ^ (2 * #C) * mass (fun i => S.moments * h i) C ≤ S.unit ^ #C * mass h C := by
  have hm := one_pos.trans_le hS.moments_one
  rw [unit, mul_pow, ← pow_mul, mul_assoc]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hl) _)
    (mass_scale_le hS.moments_one fun i _ => hh i) (mass_pos fun i _ => mul_pos hm (hh i)).le
    (by positivity)

/-- The bound for a cumulant of functions of the sizes `moments * h`. -/
theorem Good.tested_le (hS : S.Good) {G : Option ι → Ω → ℝ} (hh : ∀ i, 0 < h i)
    (hf : Tested μ S.moments G (fun i => S.moments * h i) C) (hC : C.Nonempty) (hl : #C ≤ S.label) :
    |cum μ G C| ≤ S.unit ^ #C * mass h C :=
  (hf.abs_cum_le hC (Nat.mul_le_mul_left 2 hl)).trans (hS.price_le hh hl)

theorem Good.abs_cum_le (hS : S.Good) {G : Option ι → Ω → ℝ} (hh : ∀ i, 0 < h i)
    (hf : Fit μ S.moments G (fun i => S.moments * h i) C) (hC : C.Nonempty) (hl : #C ≤ S.label) :
    |cum μ G C| ≤ S.unit ^ #C * mass h C :=
  (Cumulant.abs_cum_le hf hC (Nat.mul_le_mul_left 2 hl)).trans (hS.price_le hh hl)

variable [Fintype ι] {H : Finset ι} {start : 𝒰 → ι → Ω → ℝ} {A : ℝ} {j e e' : ℕ} {s : State ι}
  {D : Dress ι Ω 𝒰}

/-- The averaged readings of a state. -/
abbrev readings (S : Tower ι Ω μ) (D : Dress ι Ω 𝒰) (u : 𝒰) : Option ι → Ω → ℝ :=
  D.eval S.model.move S.extra u

omit [IsProbabilityMeasure μ] in
theorem Valid.height_pos (V : S.Valid H start A j e e' s D) (hS : S.Good) (i : ι) :
    0 < S.height s D i := (V.entry i).height_pos hS

omit [IsProbabilityMeasure μ] in
theorem Valid.tame (V : S.Valid H start A j e e' s D) (hS : S.Good) (u : 𝒰) (k : Option ι) :
    Tame (S.readings D u k) := by
  cases k with
  | none => exact hS.extra_tame
  | some i => exact S.model.tame ((V.entry i).lip_avg hS u)

theorem Valid.averaged_mean (V : S.Valid H start A j e e' s D) (u : 𝒰) (i : ι) :
    ∫ ω, S.readings D u (some i) ω ∂μ = 0 := by
  refine (mean_avg (S.model.tame ((V.entry i).lip u)) S.model.measure _).trans ?_
  rw [(V.entry i).mean u, mul_zero]

theorem Valid.size (V : S.Valid H start A j e e' s D) (hS : S.Good) (u : 𝒰) (i : ι) :
    Size μ S.moments (S.moments * S.height s D i) (S.readings D u (some i)) :=
  ((V.entry i).moment u).size (V.tame hS u (some i)) (V.height_pos hS i).le hS.moments_two

omit [IsProbabilityMeasure μ] in
theorem Valid.tested_tame (V : S.Valid H start A j e e' s D) (hS : S.Good)
    {Z : Ω → ℝ} (hZ : S.Probe Z) (u : 𝒰) (k : Option ι) :
    Tame ((S.attach Z).readings D u k) := by
  cases k with
  | none => exact hZ.tame
  | some i => exact V.tame hS u (some i)

theorem Valid.tested (V : S.Valid H start A j e e' s D) (hS : S.Good)
    {Z : Ω → ℝ} (hZ : S.Probe Z) (u : 𝒰) (C : Finset (Option ι)) :
    Tested μ S.moments ((S.attach Z).readings D u) (fun i => S.moments * S.height s D i) C :=
  ⟨V.tested_tame hS hZ u,hZ.pairs,fun i _ =>
    ⟨mul_pos (one_pos.trans_le hS.moments_one) (V.height_pos hS i), V.size hS u i⟩⟩

theorem Valid.fit (V : S.Valid H start A j e e' s D) (hS : S.Good) (u : 𝒰)
    (C : Finset (Option ι)) :
    Fit μ S.moments (S.readings D u) (fun i => S.moments * S.height s D i) C :=
  ⟨V.tame hS u, hS.extra_square, fun i _ =>
    ⟨mul_pos (one_pos.trans_le hS.moments_one) (V.height_pos hS i), V.size hS u i⟩⟩

omit [IsProbabilityMeasure μ] in
theorem Valid.card_sum (V : S.Valid H start A j e e' s D) : ∑ C ∈ s.blocks, #C ≤ S.label :=
  (sum_le_sum fun _ _ => card_le_load fun i => (V.entry i).count).trans V.total

omit [IsProbabilityMeasure μ] in
theorem Valid.card_le (V : S.Valid H start A j e e' s D) (hC : C ∈ s.blocks) : #C ≤ S.label :=
  (single_le_sum (f := fun C => #C) (fun _ _ => Nat.zero_le _) hC).trans V.card_sum

omit [Fintype ι] [IsProbabilityMeasure μ] [DecidableEq ι] in
theorem nonempty_of_two (hC : 2 ≤ #C) : C.Nonempty := card_pos.1 (by omega)

theorem Valid.tested_le (V : S.Valid H start A j e e' s D) (hS : S.Good) {Z : Ω → ℝ} (hZ : S.Probe Z) (u : 𝒰)
    (hC : C ∈ s.blocks) :
    |cum μ ((S.attach Z).readings D u) C| ≤ S.unit ^ #C * mass (S.height s D) C :=
  hS.tested_le (V.height_pos hS) (V.tested hS hZ u C) (nonempty_of_two (V.family.two C hC))
    (V.card_le hC)

theorem Valid.abs_cum_le (V : S.Valid H start A j e e' s D) (hS : S.Good) (u : 𝒰)
    (hC : C ∈ s.blocks) :
    |cum μ (S.readings D u) C| ≤ S.unit ^ #C * mass (S.height s D) C :=
  hS.abs_cum_le (V.height_pos hS) (V.fit hS u C) (nonempty_of_two (V.family.two C hC))
    (V.card_le hC)

/-- The change of the value when the cumulant of one block changes. -/
theorem Valid.block_test (V : S.Valid H start A j e e' s D) (hS : S.Good) {Z : Ω → ℝ} (hZ : S.Probe Z) (u : 𝒰)
    (hC : C ∈ s.blocks) {X δ : ℝ} (hδ : 0 ≤ δ)
    (hX : |cum μ ((S.attach Z).readings D u) C - X| ≤ δ * (S.unit ^ #C * mass (S.height s D) C)) :
    |D.coef u * ∏ B ∈ s.blocks, cum μ ((S.attach Z).readings D u) B -
      D.coef u * (X * ∏ B ∈ s.blocks.erase C, cum μ ((S.attach Z).readings D u) B)| ≤
        δ * (S.unit ^ S.label * (A * S.weight s)) := by
  have hq := hS.unit_one
  have hq0 := one_pos.trans_le hq
  have hm (B : Finset (Option ι)) : 0 < mass (S.height s D) B :=
    mass_pos fun i _ => V.height_pos hS i
  rw [← mul_prod_erase _ _ hC, ← mul_sub, ← sub_mul, abs_mul, abs_mul, abs_prod]
  have h1 : ∏ B ∈ s.blocks.erase C, |cum μ ((S.attach Z).readings D u) B| ≤
      ∏ B ∈ s.blocks.erase C, S.unit ^ #B * mass (S.height s D) B :=
    prod_le_prod₀ (fun _ _ => abs_nonneg _) fun B hB => V.tested_le hS hZ u (mem_erase.1 hB).2
  have h2 : 0 ≤ ∏ B ∈ s.blocks.erase C, |cum μ ((S.attach Z).readings D u) B| :=
    prod_nonneg fun _ _ => abs_nonneg _
  calc |D.coef u| * (|cum μ ((S.attach Z).readings D u) C - X| *
        ∏ B ∈ s.blocks.erase C, |cum μ ((S.attach Z).readings D u) B|) ≤
      |D.coef u| * (δ * (S.unit ^ #C * mass (S.height s D) C) *
        ∏ B ∈ s.blocks.erase C, S.unit ^ #B * mass (S.height s D) B) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hX h1 h2
          (mul_nonneg hδ (mul_pos (pow_pos hq0 _) (hm C)).le)) (abs_nonneg _)
    _ = δ * (|D.coef u| * ∏ B ∈ s.blocks, S.unit ^ #B * mass (S.height s D) B) := by
        rw [← mul_prod_erase _ (fun B => S.unit ^ #B * mass (S.height s D) B) hC]; ring
    _ = δ * (S.unit ^ (∑ B ∈ s.blocks, #B) *
        (|D.coef u| * ∏ B ∈ s.blocks, mass (S.height s D) B)) := by
        rw [prod_mul_distrib, prod_pow_eq_pow_sum]; ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_right₀ hq V.card_sum)
          (V.budget u) ?_ (pow_pos hq0 _).le) hδ
        exact mul_nonneg (abs_nonneg _) (prod_nonneg fun B _ => (hm B).le)

theorem Valid.block_error (V : S.Valid H start A j e e' s D) (hS : S.Good) (u : 𝒰)
    (hC : C ∈ s.blocks) {X δ : ℝ} (hδ : 0 ≤ δ)
    (hX : |cum μ (S.readings D u) C - X| ≤ δ * (S.unit ^ #C * mass (S.height s D) C)) :
    |D.coef u * ∏ B ∈ s.blocks, cum μ (S.readings D u) B -
      D.coef u * (X * ∏ B ∈ s.blocks.erase C, cum μ (S.readings D u) B)| ≤
        δ * (S.unit ^ S.label * (A * S.weight s)) :=
  V.block_test hS hS.probe u hC hδ hX

/-- The bound for the value of a state. -/
theorem Valid.test_value (V : S.Valid H start A j e e' s D) (hS : S.Good) {Z : Ω → ℝ} (hZ : S.Probe Z) [Fintype 𝒰]
    (a : 𝒰 → ℝ) : |value μ S.model.move Z a s.blocks D| ≤
      (∑ u, |a u|) * (S.unit ^ S.label * (A * S.weight s)) := by
  have hq := hS.unit_one
  rw [value, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u _ => ?_)
  rw [abs_mul, abs_mul, abs_prod]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hm (B : Finset (Option ι)) : 0 < mass (S.height s D) B :=
    mass_pos fun i _ => V.height_pos hS i
  calc |D.coef u| * ∏ C ∈ s.blocks, |cum μ ((S.attach Z).readings D u) C| ≤
      |D.coef u| * ∏ C ∈ s.blocks, S.unit ^ #C * mass (S.height s D) C :=
        mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun _ _ => abs_nonneg _)
          fun C hC => V.tested_le hS hZ u hC) (abs_nonneg _)
    _ = S.unit ^ (∑ C ∈ s.blocks, #C) *
        (|D.coef u| * ∏ C ∈ s.blocks, mass (S.height s D) C) := by
        rw [prod_mul_distrib, prod_pow_eq_pow_sum]; ring
    _ ≤ _ := mul_le_mul (pow_le_pow_right₀ hq V.card_sum) (V.budget u)
        (mul_nonneg (abs_nonneg _) (prod_nonneg fun B _ => (hm B).le)) (by positivity)

theorem Valid.abs_value_le (V : S.Valid H start A j e e' s D) (hS : S.Good) [Fintype 𝒰]
    (a : 𝒰 → ℝ) : |value μ S.model.move S.extra a s.blocks D| ≤
      (∑ u, |a u|) * (S.unit ^ S.label * (A * S.weight s)) :=
  V.test_value hS hS.probe a

end Tower

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant
end
