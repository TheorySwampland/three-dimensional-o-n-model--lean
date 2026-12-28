module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Joint.Basic

/-! # Fresh private labels for replicated magnetic answers -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Joint.Copy

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

variable (X : ℝ) (D : Finset White.Tag) (A : Finset Tag) (n : ℕ)

/-- Reserve all first coordinates already used for two-bit answers. -/
def make : Copies X D n where
  tag :=
    { toFun := fun u => (A.sup Prod.fst + 1 + (Fintype.equivFin _ u).val,
        {u.1.val.1},Real.sqrt (u.1.val.2 / X) / Real.sqrt n)
      inj' := by
        intro u v h
        exact (Fintype.equivFin _).injective (Fin.ext (Nat.add_left_cancel (congrArg Prod.fst h))) }
  support _ := rfl
  amplitude _ := rfl

theorem disjoint : Disjoint A (make X D A n).labels := by
  apply Finset.disjoint_left.mpr
  intro a ha hb
  obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp hb
  have h := Finset.le_sup (f := Prod.fst) ha
  change A.sup Prod.fst + 1 + (Fintype.equivFin _ u).val ≤ A.sup Prod.fst at h
  omega

theorem sum_labels {X : ℝ} {D : Finset White.Tag} {n : ℕ}
    (c : Copies X D n) (f : Tag → ℝ) :
    ∑ a ∈ c.labels, f a = ∑ d : ↥D, ∑ i : Fin n, f (c.tag (d,i)) := by
  rw [Copies.labels,Finset.sum_map,Fintype.sum_prod_type]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Joint.Copy
end
