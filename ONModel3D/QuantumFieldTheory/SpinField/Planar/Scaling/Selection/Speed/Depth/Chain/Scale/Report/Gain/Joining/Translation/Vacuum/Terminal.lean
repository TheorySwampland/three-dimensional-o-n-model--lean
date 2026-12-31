module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Vacuum.Coarse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Once only the terminal objects remain, a small absolute sum suffices to keep the evaluated partition away from zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Vacuum

open Reference Finset Logarithm
open Real (exp)
open Reference.Gas (difference)
open scoped Classical Topology

variable {I A : Type*} [CommRing A] [Algebra ℂ A] {G : Gas I} {S : Finset I}
    {V : I → A} {φ : A →ₗ[ℂ] ℂ} {w : I → ℝ}

def EndCost (G : Gas I) (S : Finset I) (V : I → A) (φ : A →ₗ[ℂ] ℂ) :=
  ∑ t ∈ (G.families S).erase ∅, ‖φ (∏ i ∈ t, V i)‖

theorem empty_member (G : Gas I) (S : Finset I) : ∅ ∈ G.families S :=
  G.mem_families.mpr ⟨empty_subset _,fun _ hi => (notMem_empty _ hi).elim⟩

theorem end_ne (hφ : φ 1 = 1) (he : EndCost G S V φ < 1) :
    φ (G.partition V S) ≠ 0 := by
  have hx := norm_sum_le ((G.families S).erase ∅) (fun t => φ (∏ i ∈ t, V i))
  have hh := sum_erase_eq_sub (f := fun t => φ (∏ i ∈ t, V i)) (empty_member G S)
  rw [hh,prod_empty,hφ,← map_sum] at hx
  change ‖φ (G.partition V S) - 1‖ ≤ EndCost G S V φ at hx
  intro hz
  rw [hz,zero_sub,norm_neg,norm_one] at hx
  exact he.not_ge hx

theorem end_cost (hw : ∀ i, 0 ≤ w i)
    (h : ∀ t ∈ G.families S, t ≠ ∅ → ‖φ (∏ i ∈ t, V i)‖ ≤ ∏ i ∈ t, w i) :
    EndCost G S V φ ≤ exp (∑ i ∈ S, w i) - 1 := by
  refine (sum_le_sum fun t ht => h t (mem_erase.mp ht).2 (mem_erase.mp ht).1).trans ?_
  have hs : (G.families S).erase ∅ ⊆ S.powerset.erase ∅ :=
    erase_subset_erase _ (filter_subset _ _)
  refine (sum_le_sum_of_subset_of_nonneg hs
    (fun t _ _ => prod_nonneg fun i _ => hw i)).trans ?_
  rw [sum_erase_eq_sub (mem_powerset.mpr (empty_subset S)),prod_empty,← prod_one_add,
    Real.exp_sum]
  exact sub_le_sub (prod_le_prod₀ (fun i _ => add_nonneg zero_le_one (hw i))
    (fun i _ => by rw [add_comm]; exact Real.add_one_le_exp _)) le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Vacuum
end
