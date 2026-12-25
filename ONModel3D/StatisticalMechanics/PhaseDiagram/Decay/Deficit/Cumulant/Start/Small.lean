module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Start.Input

/-! The cumulants without a report satisfy the smallness condition for the start in a thin layer,
from their square sums and fourth norms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Start

open Finset MeasureTheory
open Table.Partition
open Deficit.Tensor (joint)

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N} {R : ℕ} {w : ℝ}

open scoped Classical in
/-- The indicator of an interval for the first coordinate. -/
def inside (w : ℝ) (R : ℕ) (τ : ℤ) (u : ℝ) (v : ↥(slab 1 w R)) : ℝ :=
  if v ∈ band (slab 1 w R) τ u R then 1 else 0

theorem band_full (hw : w ≤ 1) (v : ↥(slab 1 w R)) : v ∈ band (slab 1 w R) 0 1 R := by
  have h := (Count.mem_slab v.2).2
  refine ⟨h.1, h.2.trans ?_⟩
  rw [Int.cast_zero, zero_add]
  exact mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg R)

variable {J : Type} [Fintype J] [DecidableEq J]

/-- The restricted cumulants lie below a table with one restricted slot. -/
theorem table_le (hw : w ≤ 1) (τ : ℤ) (u : ℝ) (mark : J → Bool) {r : ℕ} (hr : 1 ≤ r) (e : J ≃ Fin r) :
    ∃ (b : Fin r) (τ' : ℤ) (u' : ℝ), (u' = u ∧ 1 ≤ marks mark ∨ u' = 1 ∧ marks mark = 0) ∧
      ∀ x : J → ↥(slab 1 w R), |act (slots (inside w R τ u) mark)
        (joint (state ν.toMeasure) (scaled i j ν R (slab 1 w R))) x| ≤
          Deficit.Tensor.restrict b (band (slab 1 w R) τ' u' R) (fun y => |zero i j ν R (slab 1 w R) y|)
            (x ∘ e.symm) := by
  classical
  have hne : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  have hz (x : J → ↥(slab 1 w R)) : joint (state ν.toMeasure) (scaled i j ν R (slab 1 w R)) x =
      zero i j ν R (slab 1 w R) (x ∘ e.symm) := (joint_equiv _ _ e.symm x).symm
  have ha (x : J → ↥(slab 1 w R)) : act (slots (inside w R τ u) mark)
      (joint (state ν.toMeasure) (scaled i j ν R (slab 1 w R))) x =
        (∏ l, if mark l = true then inside w R τ u (x l) else 1) *
          zero i j ν R (slab 1 w R) (x ∘ e.symm) := by
    rw [← hz]; exact act_diag _ _ x
  have h01 (x : J → ↥(slab 1 w R)) (l : J) : 0 ≤ (if mark l = true then inside w R τ u (x l) else 1) ∧
      (if mark l = true then inside w R τ u (x l) else 1) ≤ 1 := by
    unfold inside; split_ifs <;> norm_num
  have hp0 (x : J → ↥(slab 1 w R)) : 0 ≤ ∏ l, if mark l = true then inside w R τ u (x l) else 1 :=
    prod_nonneg fun l _ => (h01 x l).1
  have hp1 (x : J → ↥(slab 1 w R)) : (∏ l, if mark l = true then inside w R τ u (x l) else 1) ≤ 1 :=
    prod_le_one₀ (fun l _ => (h01 x l).1) fun l _ => (h01 x l).2
  rcases Nat.eq_zero_or_pos (marks mark) with h0 | h0
  · refine ⟨⟨0, hr⟩, 0, 1, .inr ⟨rfl, h0⟩, fun x => ?_⟩
    rw [Deficit.Tensor.restrict, ite_eq_left (band_full hw _), ha, abs_mul, abs_of_nonneg (hp0 x)]
    exact mul_le_of_le_one_left (abs_nonneg _) (hp1 x)
  · obtain ⟨l, hl⟩ := card_pos.1 h0
    have hl' : mark l = true := (mem_filter.1 hl).2
    refine ⟨e l, τ, u, .inl ⟨rfl, h0⟩, fun x => ?_⟩
    rw [Deficit.Tensor.restrict, ha, abs_mul, abs_of_nonneg (hp0 x)]
    have hx : (x ∘ e.symm) (e l) = x l := congrArg x (e.symm_apply_apply l)
    rw [hx]
    by_cases hb : x l ∈ band (slab 1 w R) τ u R
    · rw [ite_eq_left hb]
      exact mul_le_of_le_one_left (abs_nonneg _) (hp1 x)
    · rw [ite_eq_right hb, prod_eq_zero (mem_univ l), zero_mul]
      rw [ite_eq_left hl']
      exact ite_eq_right hb

/-- The bounds of module 五 at one record and thickness. -/
structure Bounded (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ)
    (w C B c : ℝ) : Prop where
  square : ∀ (τ : ℤ) (u : ℝ), 1/R ≤ u → u ≤ 1 → ∀ r ≥ 4, ∀ a : Fin r,
    Deficit.Tensor.square (Deficit.Tensor.restrict a (band (slab 1 w R) τ u R) (zero i j ν R (slab 1 w R))) ≤
      (C*r)^(B*r) * w^(c*r) * u^c
  low : ∀ r : ℕ, r = 2 ∨ r = 3 → ∀ a b : Fin r, ∀ (τ : ℤ) (u : ℝ), 1/R ≤ u → u ≤ 1 →
    Schatten.norm 4 (unfold a (Deficit.Tensor.restrict b (band (slab 1 w R) τ u R)
      fun x => |zero i j ν R (slab 1 w R) x|)) ≤ C * (w^c * u^c)

theorem small_zero {C B c t θ u : ℝ} (hH : Bounded i j ν R w C B c) (hR : 1 ≤ R)
    (hw : w ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hu : 1/R ≤ u) (hu1 : u ≤ 1) (hlow : C * w^c ≤ t^3) {m : ℕ}
    (hhigh : ∀ r : ℕ, 4 ≤ r → r ≤ m → (C*r)^(B*r) * w^(c*r) ≤ t^r) (huθ : u^c ≤ θ^4) (τ : ℤ) :
    Small (state ν.toMeasure) (scaled i j ν R (slab 1 w R)) (inside w R τ u) t θ m 4 := by
  classical
  have hR0 : (0:ℝ) < R := by exact_mod_cast hR
  have hR1 : 1/(R:ℝ) ≤ 1 := by rw [div_le_one hR0]; exact_mod_cast hR
  have hgain (J : Type) [Fintype J] (mark : J → Bool) (hm : marks mark ≤ 4) {u' : ℝ}
      (h : u' = u ∧ 1 ≤ marks mark ∨ u' = 1 ∧ marks mark = 0) :
      1/R ≤ u' ∧ u' ≤ 1 ∧ 0 ≤ u'^c ∧ u'^c ≤ θ^marks mark := by
    rcases h with ⟨rfl, -⟩ | ⟨rfl, h0⟩
    · exact ⟨hu, hu1, Real.rpow_nonneg ((by positivity : (0:ℝ) ≤ 1/R).trans hu) _,
        huθ.trans (pow_le_pow_of_le_one hθ hθ1 hm)⟩
    · exact ⟨hR1, le_rfl, by rw [Real.one_rpow]; norm_num, by rw [h0, Real.one_rpow, pow_zero]⟩
  constructor
  · intro J _ _ h2 h3 mark hm s _ hs hs'
    refine four_low (fun a => ?_) h3 s hs hs'
    let e : J ≃ Fin (Fintype.card J) := Fintype.equivFin J
    obtain ⟨b, τ', u', hu', hle⟩ := table_le (i := i) (j := j) (ν := ν) (R := R) hw τ u mark (by omega) e
    obtain ⟨g1, g2, g3, g4⟩ := hgain J mark hm hu'
    have h4 := hH.low (Fintype.card J) (by omega) (e a) b τ' u' g1 g2
    have h5 : Four (Deficit.Tensor.slot (e a) (Deficit.Tensor.restrict b (band (slab 1 w R) τ' u' R)
        fun x => |zero i j ν R (slab 1 w R) x|)) (∏ l, fac t θ mark l) := by
      refine four_iff.2 ⟨prod_nonneg fun l _ => fac_nonneg ht hθ mark l, h4.trans ?_⟩
      rw [prod_fac]
      calc C * (w^c * u'^c) = C * w^c * u'^c := by ring
        _ ≤ t^3 * θ^marks mark := mul_le_mul hlow g4 g3 (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one ht ht1 h3) (by positivity)
    let f : ({l // l ≠ a} → ↥(slab 1 w R)) ≃ ({l // l ≠ e a} → ↥(slab 1 w R)) :=
      (e.subtypeEquiv fun l => by simp).arrowCongr (Equiv.refl _)
    refine four_abs (isCross_four.equiv h5 (Equiv.refl _) f) fun v y => (hle _).trans (le_of_eq ?_)
    refine congrArg _ (funext fun l => ?_)
    by_cases hl : l = e a
    · subst hl
      simp
    · have hl' : e.symm l ≠ a := fun h => hl (by rw [← h, e.apply_symm_apply])
      simp only [Function.comp_apply, hl, hl', dite_false]
      rfl
  · intro J _ _ h4 h5 mark hm
    let e : J ≃ Fin (Fintype.card J) := Fintype.equivFin J
    obtain ⟨b, τ', u', hu', hle⟩ := table_le (i := i) (j := j) (ν := ν) (R := R) hw τ u mark (by omega) e
    obtain ⟨g1, g2, g3, g4⟩ := hgain J mark hm hu'
    have h6 := hH.square τ' u' g1 g2 (Fintype.card J) h4 b
    refine (size_mono hle).trans ?_
    have h7 : size (fun x : J → ↥(slab 1 w R) => Deficit.Tensor.restrict b (band (slab 1 w R) τ' u' R)
        (fun y => |zero i j ν R (slab 1 w R) y|) (x ∘ e.symm)) =
          Deficit.Tensor.square (Deficit.Tensor.restrict b (band (slab 1 w R) τ' u' R) (zero i j ν R (slab 1 w R))) := by
      rw [square_eq, ← size_equiv (e.arrowCongr (Equiv.refl _))]
      simp only [size]
      congr 1
      refine sum_congr rfl fun x _ => ?_
      change (Deficit.Tensor.restrict b _ _ (x ∘ e.symm)) ^ 2 = (Deficit.Tensor.restrict b _ _ (x ∘ e.symm)) ^ 2
      simp only [Deficit.Tensor.restrict]
      split_ifs
      · rw [sq_abs]
      · rfl
    rw [h7, prod_fac]
    refine h6.trans (mul_le_mul (hhigh _ h4 h5) g4 g3 (by positivity))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Start
end
