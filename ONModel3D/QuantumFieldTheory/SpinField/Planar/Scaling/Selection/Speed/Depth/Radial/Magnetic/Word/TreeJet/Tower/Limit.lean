module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Tower.Close
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Jet.Moment
import Mathlib.Tactic.Positivity

/-! Marginal moments of private readings suffice to estimate the replacement error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet

open Filter Finset Real WordJet PowerSeries
open scoped Classical Topology

variable {Ω I J Y : Type} [Fintype Ω] [Fintype I] [Fintype J] [Fintype Y]
    {k n p j : ℕ} {r δ R M K α : ℝ} {v w x y : Direction}
variable (Q : Model Ω) (T : Kernel Ω Y) (P : Kernel Ω I) (V : Kernel Ω J)

namespace Model

def price (k p : ℕ) := moment k p (Q.charge P) (Q.tilt P)

theorem remote (k p : ℕ) :
    moment k p (Q.charge (joint T P V)) (fun z => Q.tilt (T.join V) (z.1,z.2.2)) =
      Q.price (T.join V) k p := by
  simp only [price,moment,Fintype.sum_prod_type]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm]
  simp only [← sum_mul,Q.outer]

theorem separated (k p : ℕ) :
    moment k p (Q.independent T P V) (fun z => Q.tilt (T.join V) (z.1,z.2.2)) ≤
      Q.price (T.join V) k p := by
  simp only [price,moment,Fintype.sum_prod_type]
  refine sum_le_sum fun y _ => ?_
  rw [sum_comm]
  by_cases h : 0 < Q.charge T y
  · simp only [← sum_mul,Q.separate _ _ _ _ _ h,le_refl]
  have hz := (Q.charge_nonneg T y).antisymm (not_lt.mp h)
  simp only [independent,← hz,div_zero,zero_mul,sum_const_zero]
  exact sum_nonneg fun j _ => mul_nonneg (Q.charge_nonneg ..)
    (pow_nonneg (add_nonneg zero_le_one (apply_nonneg ..)) _)

theorem common (k p : ℕ) :
    moment k p (Q.charge (joint T P V)) (fun z => Q.tilt T z.1) = Q.price T k p := by
  simp only [price,moment,Fintype.sum_prod_type,← sum_mul,Q.inner,Q.left]

theorem local_cost (k p : ℕ) :
    moment k p (Q.charge (joint T P V)) (fun z => Q.tilt (T.join P) (z.1,z.2.1)) =
      Q.price (T.join P) k p := by
  simp only [price,moment,Fintype.sum_prod_type,← sum_mul,Q.inner]

end Model

namespace Model

def cost (k : ℕ) (r : ℝ) :=
  defect k r (Q.charge (joint T P V)) (Q.tilt (joint T P V))
    (fun z => Q.tilt (T.join V) (z.1,z.2.2))
    (fun z => Q.tilt (T.join P) (z.1,z.2.1)) (fun z => Q.tilt T z.1)

def variation := ∑ z, |Q.charge (joint T P V) z-Q.independent T P V z|

theorem accurate (hδ : 0 < δ) (hd : δ ≤ 1/2) (hM : 16 ≤ M)
    (hr : 0 ≤ r) (hu : r ≤ 1)
    (hA : Q.price (joint T P V) k 2 ≤ M)
    (hV : Q.price (T.join V) k 2 ≤ M)
    (hL : Q.price T k (p+2) ≤ R) (hP : Q.price (T.join P) k (p+2) ≤ R)
    (hp : (r/δ)^p * R ≤ (M^8)⁻¹) (ht : Q.variation T P V ≤ (M^8)⁻¹)
    (hc : Q.cost T P V k r ≤ (M^8)⁻¹) :
    Q.Accurate T P V k r δ M⁻¹ := by
  unfold Accurate discrepancy
  refine Bounds.estimate ⟨fun _ => Q.density_zero _,Q.charge_nonneg _,Q.independent_nonneg _ _ _,
    (second (Q.charge_nonneg _) hr hu).trans hA,?_,?_,ht,hc,?_,?_⟩ hδ.le hd hM
  · exact (second (Q.charge_nonneg _) hr hu).trans ((Q.remote T P V _ _).trans_le hV)
  · exact (second (Q.independent_nonneg T P V) hr hu).trans
      ((Q.separated T P V _ _).trans hV)
  · refine (clipped (Q.charge_nonneg _) (fun _ => Q.density_zero _) hr hu hδ p).trans
      (le_trans ?_ hp)
    exact mul_le_mul_of_nonneg_left ((Q.common T P V _ _).trans_le hL) (by positivity)
  · refine (clipped (Q.charge_nonneg _) (fun _ => Q.density_zero _) hr hu hδ p).trans
      (le_trans ?_ hp)
    exact mul_le_mul_of_nonneg_left ((Q.local_cost T P V _ _).trans_le hP) (by positivity)

end Model

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end
