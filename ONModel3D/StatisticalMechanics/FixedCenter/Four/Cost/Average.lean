module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Cost.Sample

/-! Express the price at each fixed pair as a spin expectation.
Averaging commutes with the finite sums of endpoint charges. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Cost

open Finset MeasureTheory LeeYang PhaseDiagram Moderate
open Chance (selected both force vacant)
open scoped Classical

variable {T : Type} [Fintype T] [DecidableEq T]
  {N : ℕ+} {a b : Fin N}

variable {c d : Fin N} {H : Space N T → ℝ} {β h s t L p M C : ℝ}

open LayerBridge.Capacity (mean_const_mul)
open Variance (chance)

variable {hab : a ≠ b}

theorem chance_sum (hH : Continuous H) (p : ℝ)
    (F : T → (T → Bool) → Space N T → ℝ) (hf : ∀ i ω, Continuous (F i ω)) :
    chance p H (fun ω σ => ∑ i, F i ω σ) = ∑ i, chance p H (F i) := by
  have h (ω) := Compare.mean_sum hH univ (F := fun i => F i ω) (fun i _ => hf i ω)
  simp only [chance, h, mul_sum]
  exact sum_comm

def diagonal (hab : a ≠ b) (H : Space N T → ℝ) (t L p : ℝ) (i : T) :=
  chance p H (fun ω σ => (data hab H t L ω σ).D i)

def joint (hab : a ≠ b) (H : Space N T → ℝ) (t L p : ℝ) (i j : T) :=
  chance p H (fun ω σ => (data hab H t L ω σ).R i j)

def base (hab : a ≠ b) (H : Space N T → ℝ) (i j : T) := mean H (kernel hab H univ i j)

namespace Model

variable (g : Model hab H h)
include g

theorem diagonal_nonneg (hp : 0 < p) (hp₁ : p ≤ 1/2) (ht : 0 < t) (hL : 8 ≤ L)
    (i : T) : 0 ≤ diagonal hab H t L p i :=
  sum_nonneg fun ω _ => mul_nonneg (Variance.coin_nonneg hp.le (by linarith) ω)
    (Record.mean_nonneg fun σ => (g.sample ht hL ω σ).diag_nonneg i)

theorem joint_nonneg (hp : 0 < p) (hp₁ : p ≤ 1/2) (ht : 0 < t) (hL : 8 ≤ L)
    (i j : T) : 0 ≤ joint hab H t L p i j :=
  sum_nonneg fun ω _ => mul_nonneg (Variance.coin_nonneg hp.le (by linarith) ω)
    (Record.mean_nonneg fun σ => (g.sample ht hL ω σ).pair_nonneg i j)

theorem sum_price (ht : 0 < t) (hL : 8 ≤ L) (p M : ℝ) :
    chance p H (fun ω σ => Upper.expense h t M (data hab H t L ω σ)) =
      M * (t * (∑ i, diagonal hab H t L p i) + h * ∑ i, ∑ j, joint hab H t L p i j) := by
  let f (i : T) (ω : T → Bool) (σ : Space N T) := (data hab H t L ω σ).D i
  let k (i j : T) (ω : T → Bool) (σ : Space N T) := (data hab H t L ω σ).R i j
  have hf (i ω) : Continuous (f i ω) := g.continuous_diag ht hL ω i
  have hk (i j ω) : Continuous (k i j ω) := g.continuous_pair ht hL ω i j
  have hs (i ω) : Continuous (fun σ => ∑ j, k i j ω σ) :=
    continuous_finsetSum _ fun j _ => hk i j ω
  have hc (ω) : Continuous (fun σ => t * ∑ i, f i ω σ) :=
    continuous_const.mul (continuous_finsetSum _ fun i _ => hf i ω)
  have hd (ω) : Continuous (fun σ => h * ∑ i, ∑ j, k i j ω σ) :=
    continuous_const.mul (continuous_finsetSum _ fun i _ => hs i ω)
  unfold Upper.expense
  rw [Variance.chance_const_mul,
    Variance.chance_add g.cont (fun ω => ⟨(hc ω).measurable, Record.exists_bound (hc ω)⟩)
      (fun ω => ⟨(hd ω).measurable, Record.exists_bound (hd ω)⟩),
    Variance.chance_const_mul, Variance.chance_const_mul, chance_sum g.cont p f hf,
    chance_sum g.cont p (fun i ω σ => ∑ j, k i j ω σ) hs]
  simp_rw [show ∀ i, chance p H (fun ω σ => ∑ j, k i j ω σ) = ∑ j, joint hab H t L p i j from
    fun i => chance_sum g.cont p (k i) (hk i)]
  rfl

end Model

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Cost
end
