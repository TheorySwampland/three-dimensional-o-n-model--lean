module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Terrace
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Climb
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Rectangle

/-! The noise of the rows of one group in moments, with the costs of the whole rectangle,
positive/controller.md, the section on the rows which end at their order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten

open Finset Matrix

variable {Ω : Type} [Fintype Ω] {T : Tree Ω} {K : ℕ} {n X Y : Type} [Fintype n] [DecidableEq n]
  [Fintype Y] [DecidableEq Y] {ζ C₀ β : ℝ} {i₀ : ℕ}

namespace Terrace

variable (S : Terrace T K n X Y ζ C₀ β i₀)

/-- The noise of the rectangle up to the stop. -/
def full (S : Terrace T K n X Y ζ C₀ β i₀) (c c' : n → ℝ) (ω : Ω) : ℝ :=
  norm 4 (stack K fun k => raise S.e c c' S.p k (held (live S.act) S.H k ω))

/-- The losses of the columns up to the stop. -/
def waste (ω : Ω) : ℝ := norm 4 (∑ k ∈ range K, lift S.e S.col S.p k (held (live S.act) S.Λ k ω))

/-- The cost of the rows of a group in terms of the rectangle. -/
def toll (ω : Ω) : ℝ := S.full S.row S.col ω ^ 2 + S.full S.col S.row ω ^ 2 + S.rough ω ^ 2 +
  (2^i₀)^2 * β * norm 4 (S.column ω) + β * S.waste ω + S.drift ω ^ 2 + (2^i₀)^2 * S.jump ω

theorem noise_eq (hβ : 0 ≤ β) (ω : Ω) : (stack K fun k => (S.span hβ).noise k ω) =
    rows (fun q => S.on q.1.val ω) (stack K fun k => raise S.e S.row S.col S.p k
      (held (live S.act) S.H k ω)) := by
  ext q b
  simp only [stack,rows,of_apply]
  change held S.on (fun j ω => raise S.e S.row S.col S.p j (held (live S.act) S.H j ω)) q.1.val ω q.2 b = _
  by_cases h : S.on q.1.val ω
  · rw [held_on h,ite_eq_left h]
  · rw [held_off h,ite_eq_right h]
    rfl

theorem noise_transpose_eq (hβ : 0 ≤ β) (hH : ∀ k ω x y, S.H k ω x y = S.H k ω y x) (ω : Ω) :
    (stack K fun k => ((S.span hβ).noise k ω)ᵀ) =
      rows (fun q => S.on q.1.val ω) (stack K fun k => raise S.e S.col S.row S.p k
        (held (live S.act) S.H k ω)) := by
  ext q b
  simp only [stack,rows,of_apply,transpose_apply]
  change held S.on (fun j ω => raise S.e S.row S.col S.p j (held (live S.act) S.H j ω)) q.1.val ω b q.2 = _
  by_cases h : S.on q.1.val ω
  · rw [held_on h,ite_eq_left h]
    have h₁ := raise_transpose (e := S.e) (c := S.row) (c' := S.col) (p := S.p) q.1.val
      (D := held (live S.act) S.H q.1.val ω) fun x y => by
        rw [held_on h.1]
        exact hH _ _ _ _
    exact congrFun (congrFun h₁ q.2) b
  · rw [held_off h,ite_eq_right h]
    rfl

theorem lost_col_le (hβ : 0 ≤ β) (ω : Ω) : norm 4 ((S.span hβ).lost S.col ω) ≤ S.waste ω := by
  have h0 (k : ℕ) : (lift S.e S.col S.p k (held (live S.act) S.Λ k ω)).PosSemidef :=
    lift_pos (held_kernel (fun k ω _ => S.loss k ω) k ω) k
  have h₁ (k : ℕ) : inner S.on (fun k ω => lift S.e S.col S.p k (held (live S.act) S.Λ k ω)) k ω = 0 ∨
      inner S.on (fun k ω => lift S.e S.col S.p k (held (live S.act) S.Λ k ω)) k ω =
        lift S.e S.col S.p k (held (live S.act) S.Λ k ω) := by
    by_cases h : S.on k ω ∧ S.on (k+1) ω
    · exact .inr (inner_on h.1 h.2)
    · exact .inl (inner_off h)
  change norm 4 (∑ k ∈ range K, inner S.on (fun k ω => lift S.e S.col S.p k
    (held (live S.act) S.Λ k ω)) k ω) ≤ _
  refine norm_mono (by norm_num) (posSemidef_sum _ fun k _ => ?_) ?_
  · rcases h₁ k with h | h <;> rw [h]
    exacts [PosSemidef.zero,h0 k]
  · rw [Below,← sum_sub_distrib]
    refine posSemidef_sum _ fun k _ => ?_
    rcases h₁ k with h | h <;> rw [h]
    · rw [sub_zero]
      exact h0 k
    · rw [sub_self]
      exact PosSemidef.zero

end Terrace

namespace JumpTerrace

variable (S : JumpTerrace T K n X Y ζ C₀ β i₀)

/-- The noise of the rectangle up to the stop. -/
def full (S : JumpTerrace T K n X Y ζ C₀ β i₀) (c c' : n → ℝ) (ω : Ω) : ℝ :=
  norm 4 (stack K fun k => raise S.e c c' S.p k (held (live S.act) S.H k ω))

/-- The losses of the columns up to the stop. -/
def waste (ω : Ω) : ℝ := norm 4 (∑ k ∈ range K, lift S.e S.col S.p k (held (live S.act) S.Λ k ω))

/-- The cost of the rows of a group in terms of the rectangle. -/
def toll (ω : Ω) : ℝ := S.full S.row S.col ω ^ 2 + S.full S.col S.row ω ^ 2 + S.rough ω ^ 2 +
  (2^i₀)^2 * β * norm 4 (S.column ω) + β * S.waste ω + S.drift ω ^ 2 + (2^i₀)^2 * S.jump ω

theorem price_le (hβ : 0 ≤ β) (hH : ∀ k ω x y, S.H k ω x y = S.H k ω y x) (ω : Ω) :
    (S.terrace.span hβ).priceWith S.jump ω ≤ S.toll ω := by
  have h₁ : norm 4 (stack K fun k => (S.terrace.span hβ).noise k ω) ^ 2 ≤ S.full S.row S.col ω ^ 2 := by
    rw [S.terrace.noise_eq hβ]
    exact pow_le_pow_left₀ (norm_nonneg _ _) (norm_rows_le _ _) 2
  have h₂ : norm 4 (stack K fun k => ((S.terrace.span hβ).noise k ω)ᵀ) ^ 2 ≤ S.full S.col S.row ω ^ 2 := by
    rw [S.terrace.noise_transpose_eq hβ hH]
    exact pow_le_pow_left₀ (norm_nonneg _ _) (norm_rows_le _ _) 2
  have h₃ : norm (7/2) ((S.terrace.span hβ).lost S.row ω) *
      norm 4 ((S.terrace.span hβ).lost S.col ω) ≤ β * S.waste ω :=
    mul_le_mul (S.terrace.lost_row_le hβ ω) (S.terrace.lost_col_le hβ ω) (norm_nonneg _ _) hβ
  exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add h₁ h₂) le_rfl) le_rfl) h₃)
    le_rfl) le_rfl

/-- The noise of the rows of a group is smaller than the cost of the rectangle by a power. -/
theorem rows_le {ζ C₀ : ℝ} (hζ : 0 < ζ) (hζ' : ζ ≤ 1/1000) (hC : 1 ≤ C₀) {p : ℝ} (hp : 0 < p) :
    ∃ B > 0, ∀ {Ω : Type} [Fintype Ω] {T : Tree Ω} {K : ℕ} {n X Y : Type} [Fintype n] [DecidableEq n]
      [Fintype Y] [DecidableEq Y] {β : ℝ} {i₀ : ℕ} (S : JumpTerrace T K n X Y ζ C₀ β i₀), 0 < β →
      (∀ k ω x y, S.H k ω x y = S.H k ω y x) →
      T.mean (fun ω => (norm 4 (rows (fun q => S.on q.1.val ω) (stack K fun k =>
        raise S.e S.row S.col S.p k (held (live S.act) S.H k ω))) ^ 2) ^ p) ≤
          B * ((((2:ℝ)^i₀)^(-(ζ/4000)))^p * T.mean fun ω => S.toll ω ^ p) := by
  obtain ⟨B,hB,h⟩ := Span.rows_le_of_charge hζ hζ' hC hp
  refine ⟨B,hB,fun {Ω} _ {T K n X Y} _ _ _ _ {β i₀} S hβ hH => ?_⟩
  have h₁ := h (S.terrace.span hβ.le) (S.charge hβ.le) hβ
  simp only [S.terrace.noise_eq hβ.le] at h₁
  refine h₁.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) hB.le)
  refine Tree.mean_mono fun ω => Real.rpow_le_rpow ?_ (S.price_le hβ.le hH ω) hp.le
  exact ((S.terrace.span hβ.le).system.size_nonneg K ω).trans
    (((S.terrace.span hβ.le).system.size_le_costWith (S.charge hβ.le) hβ ω).trans
      ((S.terrace.span hβ.le).costWith_le S.jump ω))

end JumpTerrace

namespace Terrace

variable (S : Terrace T K n X Y ζ C₀ β i₀)

theorem price_le (hβ : 0 ≤ β) (hH : ∀ k ω x y, S.H k ω x y = S.H k ω y x) (ω : Ω) :
    (S.span hβ).price ω ≤ S.toll ω :=
  S.tested.price_le hβ hH ω

/-- The full Hilbert–Schmidt bound as a specialization of the estimate on tested columns. -/
theorem rows_le {ζ C₀ : ℝ} (hζ : 0 < ζ) (hζ' : ζ ≤ 1/1000) (hC : 1 ≤ C₀) {p : ℝ} (hp : 0 < p) :
    ∃ B > 0, ∀ {Ω : Type} [Fintype Ω] {T : Tree Ω} {K : ℕ} {n X Y : Type} [Fintype n] [DecidableEq n]
      [Fintype Y] [DecidableEq Y] {β : ℝ} {i₀ : ℕ} (S : Terrace T K n X Y ζ C₀ β i₀), 0 < β →
      (∀ k ω x y, S.H k ω x y = S.H k ω y x) →
      T.mean (fun ω => (norm 4 (rows (fun q => S.on q.1.val ω) (stack K fun k =>
        raise S.e S.row S.col S.p k (held (live S.act) S.H k ω))) ^ 2) ^ p) ≤
          B * ((((2:ℝ)^i₀)^(-(ζ/4000)))^p * T.mean fun ω => S.toll ω ^ p) := by
  obtain ⟨B,hB,h⟩ := JumpTerrace.rows_le hζ hζ' hC hp
  exact ⟨B,hB,fun {Ω} _ {T K n X Y} _ _ _ _ {β i₀} S => h S.tested⟩

end Terrace

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten
end
