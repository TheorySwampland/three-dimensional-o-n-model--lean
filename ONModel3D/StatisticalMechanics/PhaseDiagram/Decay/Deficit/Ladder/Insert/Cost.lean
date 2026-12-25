module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Rectangle
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Create.Block
import Mathlib.Algebra.Order.Star.Real

/-! Costs of tables with values in a function space which are additive and contract under
operators on the rows: the Schatten norms with observation rows, and the cost of a family of prefix
products. See positive/creation.md (4), (5) and positive/insert.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert

open Matrix Finset Schatten

/-- A cost of tables with values in `ι → ℝ`. -/
structure Costing (ι : Type) where
  le : ∀ {W : Type} [Fintype W] [DecidableEq W], (W → ι → ℝ) → ℝ → Prop
  zero : ∀ {W : Type} [Fintype W] [DecidableEq W], le (fun (_ : W) (_ : ι) => 0) 0
  add : ∀ {W : Type} [Fintype W] [DecidableEq W] {M N : W → ι → ℝ} {c d : ℝ},
    le M c → le N d → le (fun w i => M w i + N w i) (c + d)
  act : ∀ {Z W : Type} [Fintype Z] [DecidableEq Z] [Fintype W] [DecidableEq W] (A : Matrix Z W ℝ)
    {M : W → ι → ℝ} {c : ℝ}, le M c → le (fun z i => ∑ w, A z w * M w i) (top A * c)
  mono : ∀ {W : Type} [Fintype W] [DecidableEq W] {M : W → ι → ℝ} {c d : ℝ}, c ≤ d → le M c → le M d

namespace Costing

variable {ι : Type} (𝒦 : Costing ι) {W Z : Type} [Fintype W] [DecidableEq W] [Fintype Z]
  [DecidableEq Z]

theorem sum {α : Type} (s : Finset α) {M : α → W → ι → ℝ} {c : α → ℝ}
    (h : ∀ x ∈ s, 𝒦.le (M x) (c x)) : 𝒦.le (fun w i => ∑ x ∈ s, M x w i) (∑ x ∈ s, c x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using 𝒦.zero (W := W)
  | insert x s hx ih =>
    simp only [sum_insert hx]
    exact 𝒦.add (h x (mem_insert_self x s)) (ih fun y hy => h y (mem_insert_of_mem hy))

theorem act_le {A : Matrix Z W ℝ} {t : ℝ} (hA : top A ≤ t) {M : W → ι → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : 𝒦.le M c) : 𝒦.le (fun z i => ∑ w, A z w * M w i) (t * c) :=
  𝒦.mono (mul_le_mul_of_nonneg_right hA hc) (𝒦.act A h)

end Costing

/-- The matrix of a table with observation rows. -/
def observed {O W C : Type} (M : W → O × C → ℝ) : Matrix (O × W) C ℝ :=
  Matrix.of fun q c => M q.2 (q.1,c)

theorem top_observed_act {O Z W : Type} [Fintype O] [Fintype Z] [Fintype W] [DecidableEq O]
    [DecidableEq W] (A : Matrix Z W ℝ) :
    top (Matrix.of fun (q : O × Z) (r : O × W) => if q.1 = r.1 then A q.2 r.2 else 0) ≤ top A := by
  refine top_le_of_quadratic (top_nonneg A) fun x => ?_
  have h (o : O) (z : Z) : ((Matrix.of fun (q : O × Z) (r : O × W) =>
      if q.1 = r.1 then A q.2 r.2 else 0) *ᵥ x) (o,z) = (A *ᵥ fun w => x (o,w)) z := by
    simp only [mulVec, dotProduct, of_apply, Fintype.sum_prod_type]
    rw [sum_eq_single o]
    · simp only [ite_true]
    · intro o' _ ho
      simp only [Ne.symm ho, ite_false, zero_mul, sum_const_zero]
    · simp
  simp only [dotProduct, Fintype.sum_prod_type, h]
  rw [mul_sum]
  exact sum_le_sum fun o _ => mulVec_dot_le A fun w => x (o,w)

/-- The Schatten norm of a table with observation rows. -/
def schattenCosting (O C : Type) [Fintype O] [DecidableEq O] [Fintype C] [DecidableEq C] {p : ℝ}
    (hp : 1 < p) : Costing (O × C) where
  le M c := norm p (observed M) ≤ c
  zero := by
    intro W _ _
    have h : (observed fun (_ : W) (_ : O × C) => (0:ℝ)) = 0 := rfl
    rw [h, norm_zero hp]
  add {W _ _ M N c d} h h' := by
    have h1 : (observed fun w i => M w i + N w i) = observed M + observed N := rfl
    rw [h1]
    exact (norm_add_le hp _ _).trans (add_le_add h h')
  act {Z W _ _ _ _} A {M c} h := by
    have h1 : (observed fun z i => ∑ w, A z w * M w i) =
        (Matrix.of fun (q : O × Z) (r : O × W) => if q.1 = r.1 then A q.2 r.2 else 0) *
          observed M := by
      refine Matrix.ext fun q c => ?_
      simp only [Matrix.mul_apply, observed, of_apply, Fintype.sum_prod_type]
      rw [sum_eq_single q.1]
      · simp only [ite_true]
      · intro o' _ ho
        simp only [Ne.symm ho, ite_false, zero_mul, sum_const_zero]
      · simp
    rw [h1]
    exact (norm_mul_le_top hp _ _).trans (mul_le_mul (top_observed_act A) h (norm_nonneg p _)
      (top_nonneg A))
  mono h h' := h'.trans h

section Prefix

variable {k k' n : Type} [Fintype k] [DecidableEq k] [Fintype k'] [DecidableEq k'] [Fintype n]
  [DecidableEq n] {Z Z' : ℕ → Matrix k n ℝ} {c c' : ℝ}

theorem cost_zero : Schatten.Cost (fun _ => (0 : Matrix k n ℝ)) 0 :=
  ⟨Unit, inferInstance, fun _ => 0, 0, 0, fun s => by rw [transpose_zero, Matrix.zero_mul], by
    rw [norm_zero (by norm_num), mul_zero]⟩

/-- The factors of a prefix product can be balanced. -/
theorem cost_balance (h : Schatten.Cost Z c) : 0 ≤ c ∧ ∃ (R : Type) (_ : Fintype R) (t : R → ℕ)
    (X : Matrix R k ℝ) (V : Matrix R n ℝ), (∀ s, Z s = Xᵀ * early t s V) ∧ top X ≤ √c ∧
      norm 4 V ≤ √c := by
  classical
  obtain ⟨R,_,t,X,V,h1,h2⟩ := h
  have hX := top_nonneg X
  have hV := norm_nonneg 4 V
  have hc : 0 ≤ c := (mul_nonneg hX hV).trans h2
  refine ⟨hc, ?_⟩
  rcases (mul_nonneg hX hV).eq_or_lt with h0 | h0
  · refine ⟨R, inferInstance, t, 0, 0, fun s => ?_, ?_, ?_⟩
    · rw [transpose_zero, Matrix.zero_mul, h1]
      rcases mul_eq_zero.mp h0.symm with h3 | h3
      · rw [eq_zero_of_top h3, transpose_zero, Matrix.zero_mul]
      · rw [eq_zero_of_norm (by norm_num : (1:ℝ) ≤ 4) h3, early_eq, Matrix.mul_zero,
          Matrix.mul_zero]
    · refine (top_le_norm (p := 2) (by norm_num) _).trans ?_
      rw [norm_zero (by norm_num)]
      exact Real.sqrt_nonneg _
    · rw [norm_zero (by norm_num)]; exact Real.sqrt_nonneg _
  · have hX' : 0 < top X := hX.lt_of_ne fun h3 => by rw [← h3, zero_mul] at h0; exact lt_irrefl _ h0
    have hV' : 0 < norm 4 V := hV.lt_of_ne fun h3 => by
      rw [← h3, mul_zero] at h0; exact lt_irrefl _ h0
    let l : ℝ := √(top X * norm 4 V)
    have hl : 0 < l := Real.sqrt_pos.mpr h0
    have hl2 : l * l = top X * norm 4 V := Real.mul_self_sqrt h0.le
    have hl' : l ≤ √c := Real.sqrt_le_sqrt h2
    refine ⟨R, inferInstance, t, (l / top X) • X, (l / norm 4 V) • V, fun s => ?_, ?_, ?_⟩
    · have h3 : l / top X * (l / norm 4 V) = 1 := by
        rw [div_mul_div_comm, hl2, div_self h0.ne']
      rw [early_eq, Matrix.mul_smul, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, h3,
        one_smul, ← early_eq, h1]
    · refine (top_smul_le _ X).trans ?_
      rw [abs_of_pos (div_pos hl hX'), div_mul_cancel₀ _ hX'.ne']
      exact hl'
    · rw [Schatten.norm_smul (p := 4) (by norm_num), abs_of_pos (div_pos hl hV'), div_mul_cancel₀ _ hV'.ne']
      exact hl'

/-- Two families of prefix products add with their costs. -/
theorem cost_add (h : Schatten.Cost Z c) (h' : Schatten.Cost Z' c') :
    Schatten.Cost (fun s => Z s + Z' s) (c + c') := by
  obtain ⟨hc,R,_,t,X,V,h1,h2,h3⟩ := cost_balance h
  obtain ⟨hc',R',_,t',X',V',h1',h2',h3'⟩ := cost_balance h'
  refine ⟨R ⊕ R', inferInstance, Sum.elim t t', fromRows X X', fromRows V V', fun s => ?_, ?_⟩
  · have h4 : early (Sum.elim t t') s (fromRows V V') = fromRows (early t s V) (early t' s V') := by
      refine Matrix.ext fun r j => ?_
      cases r <;> rfl
    rw [h4, transpose_fromRows, fromCols_mul_fromRows, ← h1, ← h1']
  · have h4 : top (fromRows X X') ≤ √(c + c') := by
      refine top_le_of_quadratic (Real.sqrt_nonneg _) fun x => ?_
      rw [Real.sq_sqrt (add_nonneg hc hc'), fromRows_mulVec]
      have h5 := mulVec_dot_le X x
      have h6 := mulVec_dot_le X' x
      have h7 := pow_le_pow_left₀ (top_nonneg X) h2 2
      have h8 := pow_le_pow_left₀ (top_nonneg X') h2' 2
      rw [Real.sq_sqrt hc] at h7
      rw [Real.sq_sqrt hc'] at h8
      have h9 := dotProduct_self_nonneg' x
      have h10 : Sum.elim (X *ᵥ x) (X' *ᵥ x) ⬝ᵥ Sum.elim (X *ᵥ x) (X' *ᵥ x) =
          (X *ᵥ x) ⬝ᵥ (X *ᵥ x) + (X' *ᵥ x) ⬝ᵥ (X' *ᵥ x) := by
        simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
      rw [h10]
      nlinarith
    have h5 : norm 4 (fromRows V V') ≤ √(c + c') := by
      refine Real.le_sqrt_of_sq_le ?_
      have h6 (r : Type) [Fintype r] (M : Matrix r n ℝ) : norm 4 M ^ 2 = norm 2 (Mᵀ * M) := by
        rw [norm_transpose_mul_self (by norm_num)]; norm_num
      rw [h6, transpose_fromRows, fromCols_mul_fromRows]
      refine (norm_add_le (by norm_num) _ _).trans (add_le_add ?_ ?_)
      · rw [← h6]
        exact (pow_le_pow_left₀ (norm_nonneg 4 V) h3 2).trans_eq (Real.sq_sqrt hc)
      · rw [← h6]
        exact (pow_le_pow_left₀ (norm_nonneg 4 V') h3' 2).trans_eq (Real.sq_sqrt hc')
    exact (mul_le_mul h4 h5 (norm_nonneg 4 _) (Real.sqrt_nonneg _)).trans_eq
      (Real.mul_self_sqrt (add_nonneg hc hc'))

theorem cost_act (A : Matrix k' k ℝ) (h : Schatten.Cost Z c) :
    Schatten.Cost (fun s => A * Z s) (top A * c) := by
  classical
  obtain ⟨R,_,t,X,V,h1,h2⟩ := h
  refine ⟨R, inferInstance, t, X * Aᵀ, V, fun s => ?_, ?_⟩
  · rw [transpose_mul, transpose_transpose, Matrix.mul_assoc, ← h1]
  · have h3 := (top_mul_le X Aᵀ).trans_eq (by rw [top_transpose])
    calc _ ≤ top X * top A * norm 4 V := mul_le_mul_of_nonneg_right h3 (norm_nonneg 4 V)
      _ = top A * (top X * norm 4 V) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (top_nonneg A)

/-- The cost of a family of prefix products as a cost of tables. -/
def prefixCosting (n : Type) [Fintype n] [DecidableEq n] : Costing (ℕ × n) where
  le M c := Schatten.Cost (fun s => Matrix.of fun w j => M w (s,j)) c
  zero := cost_zero
  add h h' := cost_add h h'
  act {_ _ _ _ _ _} A {M c} h := by
    have h1 := cost_act A h
    refine (congrArg (fun Z => Schatten.Cost Z _) (funext fun s => Matrix.ext fun z j => ?_)).mp h1
    simp only [Matrix.mul_apply, of_apply]
  mono h h' := by
    obtain ⟨R,_,t,X,V,h1,h2⟩ := h'
    exact ⟨R, inferInstance, t, X, V, h1, h2.trans h⟩

end Prefix

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert
end
