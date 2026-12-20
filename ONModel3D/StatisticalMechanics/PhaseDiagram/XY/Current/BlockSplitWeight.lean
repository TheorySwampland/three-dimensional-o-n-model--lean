module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.BlockSplit
import Mathlib.Data.Fintype.BigOperators

/-! The factorial weight of the bonds and the uniform matching factors
separate over the same exterior and block coordinates. This calculation
precedes the balance and compatibility tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label

namespace Placement

variable {Λ U V S : Finset Site} {n : ℕ} (P : Placement Λ U V n) (hS : S ⊆ V)

open scoped Classical

theorem split_prod {I J : Type} {M : Type*} [Fintype I] [Fintype J] [CommMonoid M]
    (k : (Fin n × I) ↪ J) [Fintype {t : J // t ∉ Set.range k}] (f : J → M) :
    ∏ x, f x = (∏ t : {t : J // t ∉ Set.range k}, f t.val) *
      ∏ i : Fin n, ∏ x, f (k (i,x)) := by
  rw [← (indices k).prod_comp f,Fintype.prod_sum_type,Fintype.prod_prod_type,mul_comm]
  rfl

def outerTapeWeight (β : ℝ) (u : P.Outer hS) : ℝ :=
  weight (fun _ => β/2) (fun e => (u.1 e).1)

def outerPairFactor (u : P.Outer hS) : ℝ :=
  ∏ x, (((∑ i, (u.2 x).1 i) / 2).factorial : ℝ)⁻¹

def outerWeight (β : ℝ) (u : P.Outer hS) : ℝ :=
  P.outerTapeWeight hS β u * P.outerPairFactor hS u

theorem outerPairFactor_pos (u : P.Outer hS) : 0 < P.outerPairFactor hS u :=
  Finset.prod_pos fun _ _ => inv_pos.mpr (by positivity)

theorem outerWeight_nonneg {β : ℝ} (hβ : 0 ≤ β) (u : P.Outer hS) :
    0 ≤ P.outerWeight hS β u :=
  mul_nonneg (weight_nonneg (fun _ => div_nonneg hβ zero_le_two) _)
    (P.outerPairFactor_pos hS u).le

theorem outerWeight_pos {β : ℝ} (hβ : 0 < β) (u : P.Outer hS) :
    0 < P.outerWeight hS β u :=
  mul_pos (Finset.prod_pos fun _ _ => div_pos (pow_pos (half_pos hβ) _) (by positivity))
    (P.outerPairFactor_pos hS u)

theorem split_tapeWeight (β : ℝ) (z : Region Λ U) :
    weight (fun _ => β/2) (fun e => (z.1 e).1) =
      P.outerTapeWeight hS β (P.split hS z).1 *
        ∏ i : Fin n, weight (fun _ => β/2) (fun e => (((P.split hS z).2 i).1 e).1) := by
  simp only [outerTapeWeight,weight,P.split_outer_bond,P.split_bond]
  exact split_prod (P.bond hS) (fun e => (β/2) ^ (z.1 e).1 / (z.1 e).1.factorial)

theorem split_pairFactor (z : Region Λ U) :
    pairFactor z.2 = P.outerPairFactor hS (P.split hS z).1 *
      ∏ i : Fin n, pairFactor ((P.split hS z).2 i).2 := by
  simp only [outerPairFactor,pairFactor,P.split_outer_site,P.split_site]
  exact split_prod (P.site hS) (fun x => (((∑ i, (z.2 x).1 i) / 2).factorial : ℝ)⁻¹)

theorem split_weight (β : ℝ) (z : Region Λ U) :
    weight (fun _ => β/2) (fun e => (z.1 e).1) * pairFactor z.2 =
      P.outerWeight hS β (P.split hS z).1 *
        ∏ i : Fin n, (weight (fun _ => β/2) (fun e => (((P.split hS z).2 i).1 e).1) *
          pairFactor ((P.split hS z).2 i).2) := by
  rw [P.split_tapeWeight hS β z,P.split_pairFactor hS z,outerWeight,Finset.prod_mul_distrib]
  ac_rfl

theorem split_weight_symm (β : ℝ) (u : P.Outer hS) (b : Fin n → Region S S) :
    weight (fun _ => β/2) (fun e => (((P.split hS).symm (u,b)).1 e).1) *
        pairFactor ((P.split hS).symm (u,b)).2 =
      P.outerWeight hS β u * ∏ i : Fin n,
        (weight (fun _ => β/2) (fun e => ((b i).1 e).1) * pairFactor (b i).2) := by
  rw [P.split_weight hS β ((P.split hS).symm (u,b)),Equiv.apply_symm_apply]

end Placement

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label
end
