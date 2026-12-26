module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer.Twin.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free.Zero
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Charge
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Window.Point

/-! The same reflection on both replicas preserves the free horizontal
edge. Pairing a field with its mirror also preserves its sign on each
level and commutes with summing over the active levels. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica

open NonGaussian
open QFTInfra.LatticeMaximalCorrelation (axisReflection)

theorem Free.mirrorDose_abs (i : Fin 3) (k : ℤ) (v : Free.Dose) :
    Free.mirrorDose i k |v| = |Free.mirrorDose i k v| := by
  ext x
  change Free.mirrorDose i k |v| x = |Free.mirrorDose i k v x|
  rw [Free.mirrorDose_apply,Free.mirrorDose_apply]
  rfl

namespace Layer

open Free (Dose edge mirrorDose mirrorDose_apply)

variable {ν : State} {K : Type} {f : K → Dose}

theorem edge_mirror (hν : IsFreeBoundaryState betaChi ν) (i : Fin 3) (k : ℤ) (x y : Site) :
    edge ν (axisReflection i k x) (axisReflection i k y) = edge ν x y := by
  have hz : siteMoment ν [] [] = 1 := by simp [siteMoment]
  simpa [Free.mirrorLegs,Free.physical_zero hν,tags,hz,siteMoment_singleton hν,edge] using
    Free.physical_mirror hν i k 0 [(true,x)] [(true,y)]

theorem edge_comm (hν : IsFreeBoundaryState betaChi ν) (x y : Site) :
    edge ν x y = edge ν y x := by
  rw [edge,edge,← neg_sub x y,Threshold.twoPoint_neg hν]

theorem twin_apply (i : Fin 3) (k : ℤ) (f : K → Dose) (j : K) (x : Site) :
    twin i k f j x = f j (axisReflection i k x) + f j x := by
  rw [twin,Finsupp.add_apply,mirrorDose_apply]

theorem twin_ne_iff (hf : ∀ j, 0 ≤ f j) (i : Fin 3) (k : ℤ) (j : K) (x : Site) :
    twin i k f j x ≠ 0 ↔ f j (axisReflection i k x) ≠ 0 ∨ f j x ≠ 0 := by
  rw [twin_apply,Ne,add_eq_zero_iff_of_nonneg (hf j _) (hf j _),not_and_or]

theorem Signed.twin (hf : Signed f) (i : Fin 3) (k : ℤ) : Signed (Layer.twin i k f) := by
  intro j
  rcases hf j with hj | hj
  · exact .inl fun x => by
      rw [twin_apply]
      exact add_nonneg (hj _) (hj _)
  · exact .inr fun x => by
      rw [twin_apply]
      exact add_nonpos (hj _) (hj _)

theorem twin_abs (i : Fin 3) (k : ℤ) (hf : Signed f) : |twin i k f| = twin i k |f| := by
  funext j
  ext x
  change |twin i k f j x| = twin i k |f| j x
  rw [twin_apply,twin_apply]
  change _ = |f j (axisReflection i k x)| + |f j x|
  rcases hf j with hj | hj
  · rw [abs_of_nonneg (add_nonneg (hj _) (hj _)),abs_of_nonneg (hj _),abs_of_nonneg (hj _)]
  · rw [abs_of_nonpos (add_nonpos (hj _) (hj _)),abs_of_nonpos (hj _),abs_of_nonpos (hj _),neg_add]

theorem twin_total (i : Fin 3) (k : ℤ) (f : K → Dose) (s : Finset K) :
    total (twin i k f) s = mirrorDose i k (total f s) + total f s := by
  ext x
  simp only [total,Finsupp.finsetSum_apply,twin_apply,Finsupp.add_apply,mirrorDose_apply,
    Finset.sum_add_distrib]

theorem Across.abs {i : Fin 3} {k : ℤ} {A : ℝ} {B : K → ℝ}
    (ha : Across ν i k f A B) : Across ν i k |f| A B where
  disjoint j l x hx := abs_eq_zero.mpr (ha.disjoint j l x (abs_ne_zero.mp hx))
  apart j l x y hx hy := ha.apart j l x y (abs_ne_zero.mp hx) (abs_ne_zero.mp hy)

end Layer
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica
