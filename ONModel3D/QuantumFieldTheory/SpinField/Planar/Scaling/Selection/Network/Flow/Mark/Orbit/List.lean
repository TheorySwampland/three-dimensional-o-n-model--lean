module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Orbit.Label

/-! The front and rear printed lists are linear functions of their original real coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Orbit

open Eliminate (Label turnList)
open Recovery.Letter.Restart.Symmetry (Signed)
open Finsupp (linearCombination)
open scoped Classical

variable {a u : ℝ} {J κ : Type} [CommRing J] [Algebra ℝ J]

theorem combination {α : Type} (f : α → Space J) (c : α →₀ ℝ) :
    linearCombination ℝ f c = ∑ i : c.support, algebraMap ℝ J (c i.val) • f i.val := by
  rw [Finsupp.linearCombination_apply,Finsupp.sum,Finset.sum_coe_sort c.support
    (fun i => algebraMap ℝ J (c i) • f i)]
  exact Finset.sum_congr rfl fun i _ => (IsScalarTower.algebraMap_smul J _ _).symm

theorem Respects.combination {g : Signed (Fin 2)} {f : Label a u → Space J} (hf : Respects g f)
    (c : Label a u →₀ ℝ) :
    sign J g (linearCombination ℝ f c) = linearCombination ℝ f (turnList (1,g) c) := by
  rw [Finsupp.linearCombination_apply _ c,Finsupp.sum,map_sum,turnList,
    Finsupp.linearCombination_apply _ c,Finsupp.sum,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← IsScalarTower.algebraMap_smul J,map_smul,hf,IsScalarTower.algebraMap_smul J,map_smul,map_smul,
    Finsupp.linearCombination_single,one_smul,IsScalarTower.algebraMap_smul J]

variable (b : Book κ) (J : Type) [CommRing J] [Algebra ℝ J]

theorem front (q : Sphere) (i : κ) :
    b.front J q i = linearCombination ℝ (direct J b.base b.unit q) (b.left i) := by
  rw [Book.front,combination]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [direct,smul_smul,← map_mul]
  rfl

theorem rear (q : Sphere) (i : κ) :
    b.rear J q i = linearCombination ℝ (inverted J b.base b.unit q) (b.right i) := by
  rw [Book.rear,combination]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [b.right_unit,inverted,smul_smul,← map_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Orbit
end
