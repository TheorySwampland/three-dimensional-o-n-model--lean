module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Stretch

/-! The noise of the rows of a fixed future in all moments, positive/controller.md, the section on
the rows which end at their order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Span

open Finset Matrix

variable {Ω : Type} [Fintype Ω] {T : Tree Ω} {K : ℕ} {n X : Type} [Fintype n] [DecidableEq n]
  {ζ C₀ c₀ : ℝ} {i₀ : ℕ} (S : Span T K n X ζ C₀ c₀ i₀)

/-- The square sums of the rows of the group at a time. -/
def current (j : ℕ) (ω : Ω) : Matrix n n ℝ := frozen S.e S.row S.p (fun k => S.G k ω) j

/-- The system of the far estimate. -/
def system : Row.System T K n n ζ (3*C₀) c₀ i₀ where
  N := S.noise
  M := S.value
  F := S.variation
  D := S.deduction
  A := held S.on S.current
  noise := S.ε
  finish := S.e
  upper := S.upper
  rough := fun ω => (S.rough_le ω).choose
  column := S.column
  deduct := fun ω => √(norm (7/2) (S.lost S.row ω)) * √(norm 4 (S.lost S.col ω))
  drift := S.drift
  jump := S.jump
  is_noise := S.is_noise
  N_known := fun j hj => held_known (S.on_known j hj.le)
    ((S.H_known j hj).comp fun D => raise S.e S.row S.col S.p j D)
  A_known := fun j hj => held_known (S.on_known j hj.le) fun ω ω' h => by
    ext a b
    have h₁ : S.G (min j (min (S.e a) (S.e b))) ω = S.G (min j (min (S.e a) (S.e b))) ω' :=
      S.G_known _ (by omega) ω ω' (T.anti (min_le_left _ _) h)
    simp only [current,frozen,of_apply,h₁]
  D_known := fun j hj => inner_known (S.on_known j hj.le) (S.on_known (j+1) hj)
    ((S.Λ_known j hj).comp fun D => -raise S.e S.row S.col S.p j D)
  step := fun j _ ω => by
    rw [variation]
    abel
  dead := fun j _ ω ρ b hb => by
    by_cases h : S.on j ω
    · rw [noise,held_on h,raise,of_apply,ite_eq_right fun k => absurd k.2 (not_lt.mpr hb)]
    · rw [noise,held_off h]
      rfl
  symm := fun j ω => by
    by_cases h : S.on j ω
    · rw [held_on h]
      ext a b
      simp only [current,frozen,of_apply,transpose_apply]
      rw [min_comm (S.e b),(S.kernel _ ω).1 (S.p b) (S.p a),mul_comm (S.row b)]
    · rw [held_off h,transpose_zero]
  dom := S.value_dom
  column_pos := fun ω x => (posSemidef_iff.mp (S.column_pos ω)).2 x
  upper_le := fun j _ ω y => by
    by_cases h : S.on j ω
    · rw [held_on h]
      exact (S.upper_le j ω h).le y
    · rw [held_off h,zero_mulVec,dotProduct_zero]
      exact (posSemidef_iff.mp (S.upper_pos ω)).2 y
  upper_norm := S.upper_norm
  rough_le := fun j hj ω y => by
    have hE := (S.rough_le ω).choose_spec
    have h₁ : ∑ c, ((S.value j ω)ᵀ *ᵥ y) c ^ 2 = ((S.value j ω)ᵀ *ᵥ y) ⬝ᵥ ((S.value j ω)ᵀ *ᵥ y) :=
      sum_congr rfl fun c _ => sq _
    rw [h₁]
    by_cases h : S.on j ω
    · rw [value,held_on h]
      exact (below_mul_transpose hE.1).mp (hE.2.2 j hj) y
    · rw [value,held_off h,transpose_zero,zero_mulVec,dotProduct_zero]
      exact (posSemidef_iff.mp hE.1).2 y
  deduct_nonneg := fun ω => by positivity
  factors := S.factors
  jump_nonneg := S.jump_nonneg
  jump_le := fun j hj ω => by
    by_cases h : S.on j ω
    · rw [noise,held_on h]
      exact S.jump_le j hj ω h
    · rw [noise,held_off h]
      simpa [Row.total] using S.jump_nonneg ω
  segments := S.mark_segments

/-- The charge needs to bound only the tested increments on the stretch. -/
theorem charge {x : Ω → ℝ} (hx : ∀ ω, 0 ≤ x ω) (h : ∀ j < K, ∀ ω, S.on j ω →
    Row.Jump (raise S.e S.row S.col S.p j (S.H j ω)) (x ω)) : S.system.Charge x := by
  refine ⟨hx,fun j hj ω => ?_⟩
  change Row.Jump (S.noise j ω) (x ω)
  by_cases hj' : S.on j ω
  · rw [noise,held_on hj']
    exact h j hj ω hj'
  · rw [noise,held_off hj']
    exact Row.Jump.zero (hx ω)

/-- The cost of the rows: both square functions of the noise, the rough bound, the columns, the
losses, the drift and the cost of the tested increments. -/
def priceWith (x : Ω → ℝ) (ω : Ω) : ℝ := norm 4 (stack K fun k => S.noise k ω) ^ 2 +
  norm 4 (stack K fun k => (S.noise k ω)ᵀ) ^ 2 + S.rough ω ^ 2 +
    (2^i₀)^2 * c₀ * norm 4 (S.column ω) + norm (7/2) (S.lost S.row ω) * norm 4 (S.lost S.col ω) +
      S.drift ω ^ 2 + (2^i₀)^2 * x ω

/-- The cost for the full Hilbert–Schmidt bound on each step. -/
def price (ω : Ω) : ℝ := S.priceWith S.jump ω

theorem norm_stack (N : ℕ → Matrix n n ℝ) :
    √(Row.total (∑ k ∈ range K, (N k)ᵀ * N k)) = norm 4 (stack K N) ^ 2 := by
  rw [Row.root_total,← stack_mul,norm_transpose_mul_self (by norm_num)]
  norm_num

theorem costWith_le (x : Ω → ℝ) (ω : Ω) : S.system.costWith x ω ≤ S.priceWith x ω := by
  have h₁ : √(Row.total (S.system.square ω)) = norm 4 (stack K fun k => S.noise k ω) ^ 2 :=
    norm_stack fun k => S.noise k ω
  have h₂ : √(Row.total (S.system.rowSquare ω)) = norm 4 (stack K fun k => (S.noise k ω)ᵀ) ^ 2 := by
    rw [← norm_stack]
    simp only [transpose_transpose]
    rfl
  have h₃ : √(Row.total (S.system.rough ω)) ≤ S.rough ω ^ 2 := by
    rw [Row.root_total]
    exact (S.rough_le ω).choose_spec.2.1
  have h₄ : S.system.deduct ω ^ 2 = norm (7/2) (S.lost S.row ω) * norm 4 (S.lost S.col ω) := by
    change (√_ * √_) ^ 2 = _
    rw [mul_pow,Real.sq_sqrt (norm_nonneg _ _),Real.sq_sqrt (norm_nonneg _ _)]
  rw [Row.System.costWith,h₁,h₂,h₄,priceWith]
  exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add le_rfl h₃) le_rfl) le_rfl) le_rfl)
    le_rfl

theorem cost_le (ω : Ω) : S.system.cost ω ≤ S.price ω := by
  exact S.costWith_le S.jump ω

/-- The noise of the rows is smaller than its cost by a power. -/
theorem rows_le_of_charge {ζ C₀ : ℝ} (hζ : 0 < ζ) (hζ' : ζ ≤ 1/1000) (hC : 1 ≤ C₀) {p : ℝ} (hp : 0 < p) :
    ∃ B > 0, ∀ {Ω : Type} [Fintype Ω] {T : Tree Ω} {K : ℕ} {n X : Type} [Fintype n] [DecidableEq n]
      {c₀ : ℝ} {i₀ : ℕ} (S : Span T K n X ζ C₀ c₀ i₀) {x : Ω → ℝ},
      S.system.Charge x → 0 < c₀ →
      T.mean (fun ω => (norm 4 (stack K fun k => S.noise k ω) ^ 2) ^ p) ≤
        B * ((((2:ℝ)^i₀)^(-(ζ/4000)))^p * T.mean fun ω => S.priceWith x ω ^ p) := by
  obtain ⟨B,hB,h⟩ := Row.far_rows_of_charge hζ hζ' (C₀ := 3*C₀) (by linarith) hp
  refine ⟨B,hB,fun {Ω} _ {T K n X} _ _ {c₀ i₀} S {x} hx hc => ?_⟩
  have h₁ := h S.system hx hc
  have h₂ (ω : Ω) : √(Row.total (S.system.square ω)) = norm 4 (stack K fun k => S.noise k ω) ^ 2 :=
    norm_stack fun k => S.noise k ω
  simp only [h₂] at h₁
  refine h₁.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) hB.le)
  exact Tree.mean_mono fun ω => Real.rpow_le_rpow
    ((S.system.size_nonneg K ω).trans (S.system.size_le_costWith hx hc ω)) (S.costWith_le x ω) hp.le

/-- The noise estimate with the full Hilbert–Schmidt bound. -/
theorem rows_le {ζ C₀ : ℝ} (hζ : 0 < ζ) (hζ' : ζ ≤ 1/1000) (hC : 1 ≤ C₀) {p : ℝ} (hp : 0 < p) :
    ∃ B > 0, ∀ {Ω : Type} [Fintype Ω] {T : Tree Ω} {K : ℕ} {n X : Type} [Fintype n] [DecidableEq n]
      {c₀ : ℝ} {i₀ : ℕ} (S : Span T K n X ζ C₀ c₀ i₀), 0 < c₀ →
      T.mean (fun ω => (norm 4 (stack K fun k => S.noise k ω) ^ 2) ^ p) ≤
        B * ((((2:ℝ)^i₀)^(-(ζ/4000)))^p * T.mean fun ω => S.price ω ^ p) := by
  obtain ⟨B,hB,h⟩ := rows_le_of_charge hζ hζ' hC hp
  exact ⟨B,hB,fun {Ω} _ {T K n X} _ _ {c₀ i₀} S => h S S.system.charge⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Span
end
