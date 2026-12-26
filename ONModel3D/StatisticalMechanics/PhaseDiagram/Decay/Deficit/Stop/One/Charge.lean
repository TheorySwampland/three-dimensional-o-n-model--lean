module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.One.Paid

/-! A common deterministic price for all segment increments of a column. Addition,
rescaling, and the full-trajectory cost of the drift. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One

open MeasureTheory Finset Matrix Ladder Endpoint Schatten
open Ladder.Insert (Scale)
open Walk (Entry)
open Report (Record)
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {K m J : ℕ}
  {site : Fin K → V} {Λ : Scale V} {I : Option (Set V)} {τ : Record K → ℕ}

abbrev Stream (K : ℕ) (V : Type) := Record K → Fin K → Entry V → Unit → ℝ

/-- The column drift paid on all orders and times. -/
def Charge (site : Fin K → V) (m J : ℕ) (Λ : Scale V) (I : Option (Set V))
    (τ : Record K → ℕ) (F : Stream K V) (a : Record K → ℝ) : Prop :=
  ∀ (z : Mask K) (ξ : Record K), norm 4 (∑ k : Fin K, if k.val < τ ξ then
    Lift.cellRows site m J Λ I k (z.act F ξ k) else 0) ≤ a ξ

namespace Charge

variable {F G : Stream K V} {a b : Record K → ℝ}

theorem congr (h : Charge site m J Λ I τ F a)
    (he : ∀ ξ k, k.val < τ ξ → G ξ k = F ξ k) (ha : ∀ ξ, a ξ ≤ b ξ) :
    Charge site m J Λ I τ G b := by
  intro z ξ
  refine le_trans (le_of_eq ?_) ((h z ξ).trans (ha ξ))
  congr 1
  refine sum_congr rfl fun k _ => ?_
  split_ifs with hk
  · exact congrArg (Lift.cellRows site m J Λ I k)
      (show z.act G ξ k = z.act F ξ k from funext fun _ => funext fun _ => by rw [Mask.act,he ξ k hk]; rfl)
  · rfl

theorem add (h : Charge site m J Λ I τ F a) (h' : Charge site m J Λ I τ G b) :
    Charge site m J Λ I τ (F+G) (a+b) := by
  intro z ξ
  refine le_trans ?_ (add_le_add (h z ξ) (h' z ξ))
  refine le_trans (le_of_eq ?_) (Schatten.norm_add_le (by norm_num) _ _)
  rw [← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun k _ => by
    ext x c
    by_cases ht : k.val < τ ξ <;> by_cases he : k.val < Report.final x <;>
      simp [ht,he,Lift.cellRows,Mask.act,mul_add]

theorem scale (h : Charge site m J Λ I τ F a) (t : ℝ) :
    Charge site m J Λ I τ (t • F) (fun ξ => |t| * a ξ) := by
  intro z ξ
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h z ξ) (abs_nonneg _))
  rw [← Schatten.norm_smul (by norm_num : (1:ℝ) < 4),smul_sum]
  refine le_of_eq (congrArg (norm 4) (sum_congr rfl fun k _ => ?_))
  ext x c
  by_cases ht : k.val < τ ξ <;> by_cases he : k.val < Report.final x <;>
    simp [ht,he,Lift.cellRows,Mask.act]
  ring

theorem of_paid {T : Schatten.Tree (Record K)} {N : ℕ → ℕ} {fixed : ∀ M, ℕ → Fin (N M)}
    {θ c γ D : ℝ} {n : ℕ} (hr : Ratio D)
    (h : ∀ z : Mask K, Cut.Paid T K fixed θ c γ τ n
      (fun k ξ => Lift.cellRows site m J Λ I k (z.act F ξ k)) a)
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (hc : 0 ≤ c) (hτ : ∀ ξ, τ ξ ≤ K) :
    Charge site m J Λ I τ F (fun ξ => D * (c * a ξ)) :=
  fun z ξ => hr.apply (h z) hθ hθ' hc hτ ξ

end Charge

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One
end
