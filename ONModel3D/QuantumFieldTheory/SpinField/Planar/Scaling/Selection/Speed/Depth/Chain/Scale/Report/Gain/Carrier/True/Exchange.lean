module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Soft
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Moves of a start cell. A long move is a sum of two moves in the same
direction. Two moves in different directions can be exchanged at the
cost of translation differences with moments of order one. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

open Finset Function MeasureTheory StatisticalMechanics NonGaussian
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω}

/-- The strip which moves the cell of width S at x by c in the direction j. -/
@[expose] def lane (e : Fin 3 → Bool) (t : Site) (S : ℕ) (j : Fin 3) (x : Site) (c : ℤ) : Ω → ℝ :=
  wedge e x (update (fun k => x k + S) j (x j + c)) t

/-- A long move is a sum of two moves. -/
theorem lane_add (e : Fin 3 → Bool) (t : Site) (S : ℕ) (j : Fin 3) (x : Site) (c d : ℤ) (σ : Ω) :
    lane e t S j x (c+d) σ = lane e t S j x c σ + lane e t S j (update x j (x j + c)) d σ := by
  have h := wedge_split e x (update (fun k => x k + S) j (x j + (c+d))) t j (x j + c) σ
  rw [update_idem] at h
  refine h.trans (congrArg (_ + ·) ?_)
  unfold lane
  refine congrArg (wedge e (update x j (x j + c)) · t σ) (funext fun i => ?_)
  by_cases hi : i = j
  · subst i
    simp only [update_self]
    ring
  · simp [update_of_ne hi]

/-- The corner box of two strips in different directions. -/
private def patch (e : Fin 3 → Bool) (t : Site) (S : ℕ) (i j : Fin 3) (x : Site) (c d : ℤ) : Ω → ℝ :=
  wedge e x (update (update (fun k => x k + S) i (x i + c)) j (x j + d)) t

/-- Moving a strip sideways is a translation difference of the corner box. -/
private theorem lane_side (e : Fin 3 → Bool) (t : Site) (S : ℕ) {i j : Fin 3} (hij : i ≠ j) (x : Site)
    (c d : ℤ) (σ : Ω) : lane e t S j (update x i (x i + c)) d σ - lane e t S j x d σ =
      nabla S i (patch e t S i j x c d) σ +
        (wedge e (jump S i + x) (jump S i + update (update (fun k => x k + S) i (x i + c)) j (x j + d)) t σ -
          wedge e (jump S i + x) (jump S i + update (update (fun k => x k + S) i (x i + c)) j (x j + d))
            (jump S i + t) σ) := by
  let r : Site := update (update (fun k => x k + S) i (x i + c + S)) j (x j + d)
  have hx : jump S i + x = update x i (x i + S) := jump_add S i x
  have hr : jump S i + update (update (fun k => x k + S) i (x i + c)) j (x j + d) = r := by
    funext k
    simp only [Pi.add_apply,r,jump]
    by_cases hk : k = j
    · subst k
      simp [hij.symm]
    · by_cases hk' : k = i
      · subst k
        simp only [Pi.single_eq_same,update_of_ne hk,update_self]
        ring
      · simp [hk,hk']
  have h₁ : wedge e x r t σ = wedge e x (update (update (fun k => x k + S) i (x i + c)) j (x j + d)) t σ +
      wedge e (update x i (x i + c)) r t σ := by
    rw [wedge_split e x r t i (x i + c) σ]
    refine congrArg (wedge e x · t σ + _) (funext fun k => ?_)
    by_cases hk : k = i
    · subst k
      simp [hij]
    · by_cases hk' : k = j
      · subst k
        simp [r,hij.symm]
      · simp [r,hk,hk']
  have h₂ : wedge e x r t σ = lane e t S j x d σ + wedge e (update x i (x i + S)) r t σ := by
    rw [wedge_split e x r t i (x i + S) σ]
    refine congrArg (· + _) ?_
    unfold lane
    refine congrArg (wedge e x · t σ) (funext fun k => ?_)
    by_cases hk : k = i
    · subst k
      simp [hij]
    · by_cases hk' : k = j
      · subst k
        simp [r,hij.symm]
      · simp [r,hk,hk']
  have h₃ : lane e t S j (update x i (x i + c)) d σ = wedge e (update x i (x i + c)) r t σ := by
    unfold lane
    refine congrArg (wedge e _ · t σ) (funext fun k => ?_)
    by_cases hk : k = j
    · subst k
      simp [r,hij.symm]
    · by_cases hk' : k = i
      · subst k
        simp [r,hk]
      · simp [r,hk,hk']
  unfold nabla patch
  rw [wedge_shift,hr,hx,h₃]
  linear_combination h₂ - h₁

/-- Two moves in different directions can be exchanged. -/
theorem soft_exchange (hν : IsFreeBoundaryState betaChi ν) (A B : ℕ) : ∃ C : ℕ → ℝ, (∀ k, 0 ≤ C k) ∧
    ∀ (e : Fin 3 → Bool) (s S : ℕ) (t x : Site) (i j : Fin 3) (c d : ℤ), 2 ≤ s → i ≠ j → S ≤ A*s →
      Near A s x → |c| ≤ A*s → |d| ≤ A*s → Out e (3*A) B s t → (∀ j, Out e (3*A) B s (jump S j + t)) →
      Soft ν S ((3*A+B)*s) C fun σ => nabla S i (lane e t S i x c) σ +
        nabla S j (lane e t S j (update x i (x i + c)) d) σ - (nabla S j (lane e t S j x d) σ +
          nabla S i (lane e t S i (update x j (x j + d)) c) σ) := by
  obtain ⟨C,hC,hx⟩ := tame_out hν (3*A) B
  refine ⟨fun k => C k + C k,fun k => add_nonneg (hC k) (hC k),?_⟩
  intro e s S t x i j c d hs hij hS hxA hc hd ht ht'
  let r : Site := update (update (fun k => x k + S) i (x i + c)) j (x j + d)
  let T (i : Fin 3) (σ : Ω) : ℝ := wedge e (jump S i + x) (jump S i + r) t σ -
    wedge e (jump S i + x) (jump S i + r) (jump S i + t) σ
  have hS' : (S:ℤ) ≤ A*s := by exact_mod_cast hS
  have hc' := abs_le.mp hc
  have hd' := abs_le.mp hd
  have h₀ : (0:ℤ) ≤ S := Int.natCast_nonneg S
  have hr (k : Fin 3) : -(2*(A*s:ℤ)) ≤ r k ∧ r k ≤ 2*(A*s) := by
    have hk := hxA k
    by_cases h₁ : k = j
    · subst k
      simp only [r,update_self]
      constructor <;> linarith only [hk.1,hk.2,hd'.1,hd'.2]
    · by_cases h₂ : k = i
      · subst k
        simp only [r,update_of_ne h₁,update_self]
        constructor <;> linarith only [hk.1,hk.2,hc'.1,hc'.2]
      · simp only [r,update_of_ne h₁,update_of_ne h₂]
        constructor <;> linarith only [hk.1,hk.2,hS',h₀]
  have hj (i k : Fin 3) : 0 ≤ jump S i k ∧ jump S i k ≤ A*s := by
    by_cases h₁ : k = i
    · subst k
      simp only [jump,Pi.single_eq_same]
      exact ⟨h₀,hS'⟩
    · simp only [jump,Pi.single_eq_of_ne h₁]
      exact ⟨le_rfl,h₀.trans hS'⟩
  have hn₁ (i : Fin 3) : Near (3*A) s (jump S i + x) := fun k => by
    have h₁ := hxA k
    have h₂ := hj i k
    rw [Pi.add_apply]
    push_cast
    constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,hS',h₀]
  have hn₂ (i : Fin 3) : Near (3*A) s (jump S i + r) := fun k => by
    have h₁ := hr k
    have h₂ := hj i k
    rw [Pi.add_apply]
    push_cast
    constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,hS',h₀]
  have hout {t : Site} (ht : Out e (3*A) B s t) (k : Fin 3) : -(((3*A+B)*s : ℕ):ℤ) ≤ t k ∧
      t k ≤ ((3*A+B)*s : ℕ) := by
    have h₁ := ht k
    have h₂ : (((3*A+B)*s : ℕ):ℤ) = (3*A+1)*s - s + B*s := by push_cast; ring
    have h₃ : (0:ℤ) ≤ (s:ℤ) := Int.natCast_nonneg s
    have h₄ : (0:ℤ) ≤ A*s := by positivity
    have h₅ : (0:ℤ) ≤ B*s := by positivity
    have h₆ : ((3*A : ℕ):ℤ) = 3*A := by push_cast; ring
    rw [h₂]
    rw [h₆] at h₁
    split_ifs at h₁ <;> constructor <;> linarith only [h₁.1,h₁.2,h₃,h₄,h₅]
  have hin {y : Site} (hy : Near (3*A) s y) (k : Fin 3) : -(((3*A+B)*s : ℕ):ℤ) ≤ y k ∧
      y k ≤ ((3*A+B)*s : ℕ) := by
    have h₁ := hy k
    have h₅ : (0:ℤ) ≤ B*s := by positivity
    push_cast at h₁ ⊢
    constructor <;> linarith only [h₁.1,h₁.2,h₅]
  have hsup (i : Fin 3) : Supported ((3*A+B)*s) (T i) :=
    (supported_wedge fun k => ⟨hin (hn₁ i) k,hin (hn₂ i) k,hout ht k⟩).sub
      (supported_wedge fun k => ⟨hin (hn₁ i) k,hin (hn₂ i) k,hout (ht' i) k⟩)
  have htame (i : Fin 3) : Tame ν.toMeasure C (T i) := hx e s _ _ _ _ hs (hn₁ i) (hn₂ i) ht (ht' i)
  have hs₁ := (Soft.one (S := S) (hsup i) (htame i) hC j).add (Soft.one (S := S) (hsup j) (htame j) hC i).neg
  refine hs₁.congr fun σ => ?_
  have h₁ (σ : Ω) := lane_side e t S hij x c d σ
  have h₂ (σ : Ω) := lane_side e t S hij.symm x d c σ
  have hr' : update (update (fun k => x k + S) j (x j + d)) i (x i + c) = r :=
    update_comm hij.symm _ _ _
  have hp : patch e t S j i x d c = patch e t S i j x c d := by
    unfold patch
    rw [hr']
  rw [hr'] at h₂
  have hc := nabla_comm (S := S) i j (patch e t S i j x c d) σ
  unfold nabla at *
  rw [hp] at h₂
  have a₁ := h₁ σ
  have a₂ := h₁ (StatisticalMechanics.shift (jump S j) σ)
  have b₁ := h₂ σ
  have b₂ := h₂ (StatisticalMechanics.shift (jump S i) σ)
  dsimp only [T]
  linear_combination a₂ - a₁ - b₂ + b₁ - hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
end
