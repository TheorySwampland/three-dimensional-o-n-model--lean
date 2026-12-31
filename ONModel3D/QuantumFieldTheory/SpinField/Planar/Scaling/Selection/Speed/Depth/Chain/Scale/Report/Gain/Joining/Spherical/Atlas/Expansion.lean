module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Observation
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Expand the finite polynomial by occupied sites and readout choices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

namespace Expansion

open MeasureTheory Finset Reference.Observation
open scoped Classical

variable {n : ℕ} {I : Type} [Fintype I]
    (G : Grid n I) (Q : FieldLaw 2) (b : Fin n → I → ℝ)

def monomial (S : Finset (Fin n)) (a : S → I) (ω : Field 2) := ∏ i : S, G.read i (a i) ω

def weight (S : Finset (Fin n)) (a : S → I) := ∏ i : S, b i (a i)

def reading (S : Finset (Fin n)) (a : S → I) :=
  ∫ ω, monomial G S a ω ∂Q.toMeasure

omit [Fintype I] in
theorem integrable (S : Finset (Fin n)) (a : S → I) :
    Integrable (monomial G S a) Q.toMeasure := by
  have h : Continuous (monomial G S a) :=
    continuous_finsetProd _ fun i _ => G.continuous i (a i)
  refine (integrable_const (μ := Q.toMeasure) (∏ _i : S, |G.B|)).mono'
    h.aestronglyMeasurable (.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs,monomial,Finset.abs_prod]
  exact prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ =>
    (G.bound i (a i) ω).trans (le_abs_self _)

theorem occupied (S : Finset (Fin n)) (ω : Field 2) :
    ∏ i ∈ S, (∑ j, G.read i j ω * b i j) =
      ∑ a : S → I, monomial G S a ω * weight b S a := by
  rw [← prod_coe_sort,Fintype.prod_sum]
  exact sum_congr rfl fun a _ => prod_mul_distrib

theorem polynomial :
    G.polynomial Q b = ∑ S ∈ (univ : Finset (Fin n)).powerset,
      ∑ a : S → I, reading G Q S a * weight b S a := by
  have hi (S : Finset (Fin n)) (a : S → I) :=
    (integrable G Q S a).mul_const (weight b S a)
  simp_rw [Grid.polynomial,prod_one_add,occupied]
  rw [integral_finsetSum _ (fun S _ => integrable_finsetSum _ (fun a _ => hi S a))]
  refine sum_congr rfl ?_
  intro S _
  rw [integral_finsetSum _ (fun a _ => hi S a)]
  exact sum_congr rfl fun a _ => integral_mul_const _ _

end Expansion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
