module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Span
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Row.Far

/-! The rows of a fixed future as a system of the far estimate, positive/controller.md, the
section on the rows which end at their order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten

open Finset Matrix

variable {Ω : Type} [Fintype Ω]

/-- Tables on a stretch of time, with a group of rows which are alive after the stretch. -/
structure Span (T : Tree Ω) (K : ℕ) (n X : Type) [Fintype n] [DecidableEq n] (ζ C₀ c₀ : ℝ)
    (i₀ : ℕ) where
  e : n → ℕ
  row : n → ℝ
  col : n → ℝ
  p : n → X
  ε : ℕ → Ω → ℝ
  G : ℕ → Ω → X → X → ℝ
  H : ℕ → Ω → X → X → ℝ
  F : ℕ → Ω → X → X → ℝ
  Λ : ℕ → Ω → X → X → ℝ
  on : ℕ → Ω → Prop
  upper : Ω → Matrix n n ℝ
  column : Ω → Matrix n n ℝ
  rough : Ω → ℝ
  drift : Ω → ℝ
  jump : Ω → ℝ
  is_noise : Row.Noise T K ε
  kernel : ∀ k ω, Kernel (G k ω)
  loss : ∀ k ω, Kernel (Λ k ω)
  G_known : ∀ k ≤ K, T.Known k (G k)
  H_known : ∀ k < K, T.Known k (H k)
  Λ_known : ∀ k < K, T.Known (k+1) (Λ k)
  step : ∀ k < K, ∀ ω x y, G (k+1) ω x y - G k ω x y = ε k ω * H k ω x y + F k ω x y - Λ k ω x y
  on_known : ∀ j ≤ K, T.Known j (on j)
  on_convex : ∀ ω i j k, i ≤ j → j ≤ k → on i ω → on k ω → on j ω
  alive : ∀ j ω, on j ω → ∀ a, row a ≠ 0 → j ≤ e a
  upper_pos : ∀ ω, (upper ω).PosSemidef
  upper_le : ∀ j ω, on j ω → Below (frozen e row p (fun k => G k ω) j) (upper ω)
  upper_norm : ∀ ω, norm (7/2) (upper ω) ≤ c₀
  column_pos : ∀ ω, (column ω).PosSemidef
  column_le : ∀ j ≤ K, ∀ ω, Below (cut e j (frozen e col p (fun k => G k ω) j)) (column ω)
  rough_le : ∀ ω, Rough K (cross e row col p fun k => G k ω) (rough ω)
  jump_nonneg : ∀ ω, 0 ≤ jump ω
  jump_le : ∀ j < K, ∀ ω, on j ω → Row.total (raise e row col p j (H j ω)) ≤ jump ω
  segments : ∀ t > 0, ∀ i ≥ i₀, ∃ (q : ℕ) (f : ℕ → Ω → Fin q),
    (q:ℝ) ≤ C₀ * (2^i)^(1/10000:ℝ) ∧ (∀ j < K, T.Known j (f j)) ∧
    (∀ ω, Row.Fibered fun j => f j ω) ∧ ∀ ω, drift ω ^ 2 ≤ t → ∃ c : Fin q → ℝ,
      (∀ b, Row.Splits K (fun j => raise e row col p j (F j ω))
        (fun j => j < K ∧ on j ω ∧ on (j+1) ω ∧ f j ω = b ∧ f (j+1) ω = b) (c b)) ∧
      ∑ b, c b ^ 2 ≤ (2^i)^(-2*ζ) * t

namespace Span

variable {T : Tree Ω} {K : ℕ} {n X : Type} [Fintype n] [DecidableEq n] {ζ C₀ c₀ : ℝ} {i₀ : ℕ}
  (S : Span T K n X ζ C₀ c₀ i₀)

/-- The losses of a weight on the inner steps. -/
def lost (c : n → ℝ) (ω : Ω) : Matrix n n ℝ :=
  ∑ k ∈ range K, inner S.on (fun k ω => lift S.e c S.p k (S.Λ k ω)) k ω

/-- The noise of the rows on the stretch. -/
def noise : ℕ → Ω → Matrix n n ℝ := held S.on fun j ω => raise S.e S.row S.col S.p j (S.H j ω)

/-- The tables on the stretch. -/
def value : ℕ → Ω → Matrix n n ℝ := held S.on fun j ω => cross S.e S.row S.col S.p (fun k => S.G k ω) j

/-- The losses on the inner steps, with the sign. -/
def deduction : ℕ → Ω → Matrix n n ℝ :=
  inner S.on fun j ω => -raise S.e S.row S.col S.p j (S.Λ j ω)

/-- The remaining variation, with the jumps at the two ends. -/
def variation (j : ℕ) (ω : Ω) : Matrix n n ℝ :=
  S.value (j+1) ω - S.value j ω - S.ε j ω • S.noise j ω - S.deduction j ω

/-- The state of a stretch: before, on, after. -/
def phase (j : ℕ) (ω : Ω) : Fin 3 := by
  classical exact if S.on j ω then 1 else if ∃ i < j, S.on i ω then 2 else 0

theorem value_dom (j : ℕ) (hj : j ≤ K) (ω : Ω) (y x : n → ℝ) (hx : ∀ b, S.e b < j → x b = 0) :
    (y ⬝ᵥ S.value j ω *ᵥ x) ^ 2 ≤ (y ⬝ᵥ held S.on (fun j ω => frozen S.e S.row S.p
      (fun k => S.G k ω) j) j ω *ᵥ y) * (x ⬝ᵥ S.column ω *ᵥ x) := by
  by_cases h : S.on j ω
  · rw [value,held_on h,held_on h]
    refine (cross_cauchy (fun k => S.kernel k ω) (S.alive j ω h) y x hx).trans ?_
    refine mul_le_mul_of_nonneg_left ((S.column_le j hj ω).le x) ?_
    have h₁ := cross_cauchy (c' := S.row) (e := S.e) (p := S.p) (fun k => S.kernel k ω)
      (S.alive j ω h) y 0 fun _ _ => rfl
    have h₂ : cut S.e j (frozen S.e S.row S.p (fun k => S.G k ω) j) =
        frozen S.e S.row S.p (fun k => S.G k ω) j := cut_eq_self fun a b hab => by
      simp only [frozen,of_apply] at hab
      have h₃ := left_ne_zero_of_mul hab
      exact ⟨S.alive j ω h a (left_ne_zero_of_mul h₃),S.alive j ω h b (right_ne_zero_of_mul h₃)⟩
    have h₃ := frozen_cut_pos (e := S.e) (c := S.row) (p := S.p) (fun k => S.kernel k ω) j
    rw [h₂] at h₃
    exact (posSemidef_iff.mp h₃).2 y
  · rw [value,held_off h,held_off h]
    simp

theorem factors (ω : Ω) : Row.Factors K (fun j => S.deduction j ω) (fun j => j < K)
    (√(norm (7/2) (S.lost S.row ω)) * √(norm 4 (S.lost S.col ω))) := by
  classical
  choose W hW using fun k => exists_raise (S.loss k ω) S.e S.p k
  let g (k : ℕ) : ℝ := if S.on k ω ∧ S.on (k+1) ω then 1 else 0
  let U (c : n → ℝ) : Matrix (Fin K × n) n ℝ := stack K fun k => g k • (W k * diagonal c)
  have hU (c : n → ℝ) : (U c)ᵀ * U c = S.lost c ω := by
    simp only [U]
    rw [stack_mul,lost]
    refine sum_congr rfl fun k _ => ?_
    by_cases h : S.on k ω ∧ S.on (k+1) ω
    · rw [inner_on h.1 h.2,← raise_self,hW k c c]
      simp [g,h]
    · rw [inner_off h]
      simp [g,h]
  have hn (q : ℝ) (hq : 1 ≤ q) (c : n → ℝ) : norm (2*q) (U c) = √(norm q (S.lost c ω)) := by
    rw [← hU c,norm_transpose_mul_self hq,Real.sqrt_sq (norm_nonneg _ _)]
  refine ⟨Fin K × n,inferInstance,fun q => q.1,-U S.row,U S.col,fun q => q.1.isLt,fun j hj => ?_,?_⟩
  · ext a b
    rw [Row.timed,Matrix.sum_apply,Fintype.sum_prod_type,sum_eq_single_of_mem ⟨j,hj⟩ (mem_univ _)]
    · change S.deduction j ω a b = _
      by_cases h : S.on j ω ∧ S.on (j+1) ω
      · have h₁ : S.deduction j ω = -((W j * diagonal S.row)ᵀ * (W j * diagonal S.col)) := by
          rw [deduction,inner_on h.1 h.2,hW j S.row S.col]
        rw [h₁,Matrix.neg_apply,Matrix.mul_apply,← sum_neg_distrib]
        refine sum_congr rfl fun i _ => ?_
        simp [U,g,h,stack,vecMulVec_apply]
      · have h₁ : S.deduction j ω = 0 := inner_off h
        rw [h₁]
        symm
        refine sum_eq_zero fun i _ => ?_
        simp [U,g,h,stack,vecMulVec_apply]
    · intro k _ hk
      refine sum_eq_zero fun i _ => ?_
      have h₁ : k.val ≠ j := fun h => hk (Fin.ext h)
      simp [h₁]
  · have h₇ := hn (7/2) (by norm_num) S.row
    have h₈ := hn 4 (by norm_num) S.col
    norm_num at h₇ h₈
    rw [Schatten.norm_neg (by norm_num),h₇,h₈]

end Span

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten
end
