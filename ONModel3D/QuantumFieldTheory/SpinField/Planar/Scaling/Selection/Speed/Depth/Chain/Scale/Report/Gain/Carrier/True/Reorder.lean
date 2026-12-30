module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Exchange
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Path
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Three long moves of a start cell are split into three short moves
followed by three moves by whole small cells. The order is changed by
three exchanges. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

open Finset Function MeasureTheory StatisticalMechanics NonGaussian
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω}

/-- The three translation differences of a path with the steps β. -/
@[expose] def route (e : Fin 3 → Bool) (t : Site) (S : ℕ) (x β : Site) (σ : Ω) : ℝ :=
  ∑ j : Fin 3, nabla S j (lane e t S j (stage x β j.val) (β j)) σ

private theorem stages (x β : Site) : stage x β 0 = x ∧ stage x β 1 = update x 0 (x 0 + β 0) ∧
    stage x β 2 = update (update x 0 (x 0 + β 0)) 1 (x 1 + β 1) := by
  refine ⟨stage_zero x β,?_,?_⟩ <;> funext k <;> fin_cases k <;> simp [stage]

/-- Short moves first, long moves by whole cells afterwards. -/
theorem soft_reorder (hν : IsFreeBoundaryState betaChi ν) (A B : ℕ) : ∃ C : ℕ → ℝ, (∀ k, 0 ≤ C k) ∧
    ∀ (e : Fin 3 → Bool) (s S : ℕ) (t x β π : Site), 2 ≤ s → S ≤ 3*A*s → Near A s x → Near A s β →
      Near A s π → Out e (9*A) B s t → (∀ j, Out e (9*A) B s (jump S j + t)) →
      Soft ν S ((9*A+B)*s) C fun σ => route e t S x (fun k => β k + π k) σ -
        (route e t S x β σ + route e t S (fun k => x k + β k) π σ) := by
  obtain ⟨C,hC,hx⟩ := soft_exchange hν (3*A) B
  refine ⟨fun k => C k + C k + C k,fun k => by have := hC k; positivity,?_⟩
  intro e s S t x β π hs hS hX hβ hπ ht ht'
  have h9 : 3*(3*A) = 9*A := by ring
  rw [← h9] at ht ht' ⊢
  have hA₀ : (0:ℤ) ≤ A*s := by positivity
  have hcast : (((3*A : ℕ):ℤ))*s = A*s+A*s+A*s := by push_cast; ring
  have habs {c : ℤ} (hc : -(A*s:ℤ) ≤ c ∧ c ≤ A*s) : |c| ≤ ((3*A : ℕ):ℤ)*s := by
    rw [abs_le,hcast]
    constructor <;> linarith only [hc.1,hc.2,hA₀]
  have hbig {y : Site} (hy : ∀ k, y k = x k ∨ y k = x k + β k ∨ y k = x k + (β k + π k)) :
      Near (3*A) s y := fun k => by
    have h₁ := hX k
    have h₂ := hβ k
    have h₃ := hπ k
    rw [hcast]
    rcases hy k with h | h | h <;> rw [h] <;> constructor <;>
      linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2,hA₀]
  let L := lane e t S
  -- the three positions at which moves are exchanged
  let y₁ : Site := update x 0 (x 0 + β 0)
  let y₂ : Site := update (update x 0 (x 0 + (β 0 + π 0))) 1 (x 1 + β 1)
  let y₃ : Site := update (update x 0 (x 0 + β 0)) 1 (x 1 + β 1)
  have n₁ : Near (3*A) s y₁ := hbig fun k => by fin_cases k <;> simp [y₁]
  have n₂ : Near (3*A) s y₂ := hbig fun k => by fin_cases k <;> simp [y₂]
  have n₃ : Near (3*A) s y₃ := hbig fun k => by fin_cases k <;> simp [y₃]
  have a₁ := hx e s S t y₁ 0 1 (π 0) (β 1) hs (by decide) hS n₁ (habs (hπ 0)) (habs (hβ 1)) ht ht'
  have a₂ := hx e s S t y₂ 1 2 (π 1) (β 2) hs (by decide) hS n₂ (habs (hπ 1)) (habs (hβ 2)) ht ht'
  have a₃ := hx e s S t y₃ 0 2 (π 0) (β 2) hs (by decide) hS n₃ (habs (hπ 0)) (habs (hβ 2)) ht ht'
  refine ((a₁.add a₂).add a₃).congr fun σ => ?_
  have hsplit (j : Fin 3) (y : Site) (c d : ℤ) (σ : Ω) : nabla S j (L j y (c+d)) σ =
      nabla S j (L j y c) σ + nabla S j (L j (update y j (y j + c)) d) σ := by
    rw [← nabla_add]
    exact congrArg (nabla S j · σ) (funext fun σ => lane_add e t S j y c d σ)
  obtain ⟨p₀,p₁,p₂⟩ := stages x fun k => β k + π k
  obtain ⟨q₀,q₁,q₂⟩ := stages x β
  obtain ⟨r₀,r₁,r₂⟩ := stages (fun k => x k + β k) π
  unfold route
  simp only [Fin.sum_univ_three,Fin.val_zero,Fin.val_one,Fin.val_two]
  rw [p₀,p₁,p₂,q₀,q₁,q₂,r₀,r₁,r₂]
  change nabla S 0 (L 0 _ _) σ + nabla S 1 (L 1 _ _) σ + nabla S 2 (L 2 _ _) σ - _ = _
  rw [hsplit,hsplit,hsplit]
  have u₁ : update (update x 0 (x 0 + (β 0 + π 0))) 1 (update x 0 (x 0 + (β 0 + π 0)) 1 + β 1) = y₂ := by
    funext k
    fin_cases k <;> simp [y₂]
  have u₂ : update y₁ 0 (y₁ 0 + π 0) = update x 0 (x 0 + (β 0 + π 0)) := by
    funext k
    fin_cases k <;> simp [y₁,add_assoc]
  have u₃ : update y₁ 1 (y₁ 1 + β 1) = y₃ := by
    funext k
    fin_cases k <;> simp [y₁,y₃]
  have u₄ : update y₂ 1 (y₂ 1 + π 1) =
      update (update x 0 (x 0 + (β 0 + π 0))) 1 (x 1 + (β 1 + π 1)) := by
    funext k
    fin_cases k <;> simp [y₂,add_assoc]
  have u₅ : update y₃ 0 (y₃ 0 + π 0) = y₂ := by
    funext k
    fin_cases k <;> simp [y₂,y₃,add_assoc]
  have u₆ : update y₃ 2 (y₃ 2 + β 2) = fun k => x k + β k := by
    funext k
    fin_cases k <;> simp [y₃]
  have u₇ : update y₂ 2 (y₂ 2 + β 2) = update (fun k => x k + β k) 0 (x 0 + β 0 + π 0) := by
    funext k
    fin_cases k <;> simp [y₂,add_assoc]
  have u₈ : update (update (update x 0 (x 0 + (β 0 + π 0))) 1 (x 1 + (β 1 + π 1))) 2
      (update (update x 0 (x 0 + (β 0 + π 0))) 1 (x 1 + (β 1 + π 1)) 2 + β 2) =
      update (update (fun k => x k + β k) 0 (x 0 + β 0 + π 0)) 1 (x 1 + β 1 + π 1) := by
    funext k
    fin_cases k <;> simp [add_assoc]
  rw [u₁,u₈]
  change _ = nabla S 0 (L 0 y₁ (π 0)) σ + nabla S 1 (L 1 (update y₁ 0 (y₁ 0 + π 0)) (β 1)) σ -
      (nabla S 1 (L 1 y₁ (β 1)) σ + nabla S 0 (L 0 (update y₁ 1 (y₁ 1 + β 1)) (π 0)) σ) +
    (nabla S 1 (L 1 y₂ (π 1)) σ + nabla S 2 (L 2 (update y₂ 1 (y₂ 1 + π 1)) (β 2)) σ -
      (nabla S 2 (L 2 y₂ (β 2)) σ + nabla S 1 (L 1 (update y₂ 2 (y₂ 2 + β 2)) (π 1)) σ)) +
    (nabla S 0 (L 0 y₃ (π 0)) σ + nabla S 2 (L 2 (update y₃ 0 (y₃ 0 + π 0)) (β 2)) σ -
      (nabla S 2 (L 2 y₃ (β 2)) σ + nabla S 0 (L 0 (update y₃ 2 (y₃ 2 + β 2)) (π 0)) σ))
  rw [u₂,u₃,u₄,u₅,u₆,u₇]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
end
