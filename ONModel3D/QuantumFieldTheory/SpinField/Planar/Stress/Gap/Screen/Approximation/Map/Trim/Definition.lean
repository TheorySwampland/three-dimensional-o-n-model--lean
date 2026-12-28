module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Approximation.Map.Algebra
public import Mathlib.Algebra.Order.Chebyshev

/-! # Removing close tuples in a transported magnetic table -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen

open Critical NonGaussian MeasureTheory Filter
open Construction
open Construction.Response (mesh mesh_val)

open scoped Classical

variable {r : ℕ}

namespace Monomial

variable (P : Monomial r) (δ : ℝ) (f : Site → Site) (w : Site → ℝ)

def trimMapEval : Observable :=
  P.mapOn f w (Finset.univ.filter (Spaced δ))

def omitted : Observable :=
  P.mapOn f w (Finset.univ.filter fun x => ¬Spaced δ x)

theorem mapEval_sub_trimMapEval : P.mapEval f w - P.trimMapEval δ f w = P.omitted δ f w := by
  funext σ
  rw [Pi.sub_apply, sub_eq_iff_eq_add, add_comm, ← P.mapOn_univ, trimMapEval, omitted]
  exact (Finset.sum_filter_add_sum_filter_not Finset.univ (Spaced δ)
    (fun x => ((∏ j, P.weight j (x j).val) * (∏ j, w (x j).val)) *
      ∏ j, (σ (f (x j).val)).val (P.color j))).symm

theorem continuous_omitted : Continuous (P.omitted δ f w) :=
  P.continuous_mapOn f w _

theorem continuous_trimMapEval : Continuous (P.trimMapEval δ f w) :=
  P.continuous_mapOn f w _

theorem trimMapEval_id : P.trimMapEval δ id 1 = P.trim δ :=
  P.mapOn_id _

end Monomial

namespace Poly

variable (P : Poly r) (δ : ℝ) (f : Site → Site) (w : Site → ℝ)

def trimMapEval : Observable :=
  fun σ => ∑ i, P.coeff i * (P.term i).trimMapEval δ f w σ

theorem continuous_trimMapEval : Continuous (P.trimMapEval δ f w) :=
  continuous_finsetSum _ fun i _ => continuous_const.mul ((P.term i).continuous_trimMapEval _ _ _)

theorem continuous_mapEval : Continuous (P.mapEval f w) :=
  continuous_finsetSum _ fun i _ => continuous_const.mul ((P.term i).continuous_mapEval _ _)

theorem mapEval_sub_trimMapEval (σ : SpinConfiguration 2) :
    P.mapEval f w σ - P.trimMapEval δ f w σ =
      ∑ i, P.coeff i * (P.term i).omitted δ f w σ := by
  rw [mapEval, trimMapEval, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_sub, ← Monomial.mapEval_sub_trimMapEval, Pi.sub_apply]

end Poly

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen
end
