module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Tower.Prediction
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Expand the projected observation in the conditionally independent triple and compare with the full law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet

open Filter Finset Real WordJet PowerSeries
open scoped Classical Topology

variable {Ω I J Y : Type} [Fintype Ω] [Fintype I] [Fintype J] [Fintype Y]
    {k n p j : ℕ} {r δ R M K α : ℝ} {v w x y : Direction}
variable (Q : Model Ω) (T : Kernel Ω Y) (P : Kernel Ω I) (V : Kernel Ω J)

namespace Model
variable (k : ℕ) (r δ : ℝ)

def discrepancy (z : Y × I × J) :=
  gap k r δ (Q.charge (joint T P V)) (Q.independent T P V)
    (Q.tilt (joint T P V)) (fun z => Q.tilt (T.join V) (z.1,z.2.2))
    (fun z => Q.tilt (T.join P) (z.1,z.2.1)) (fun z => Q.tilt T z.1) z

theorem identity (f : I → Direction) (g : J → Direction) :
    Q.law (report P f * report V g) -
      Q.law (report T (Q.predict T P k r δ f) * report V g) =
    ∑ z, Q.discrepancy T P V k r δ z * (f z.2.1*g z.2.2) := by
  rw [joint_mul T P V,report_mul,Q.measured,Q.measured]
  simp only [Fintype.sum_prod_type]
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun o _ => ?_
  rw [sum_comm,← sum_sub_distrib,sum_comm (f := fun i j =>
    Q.discrepancy T P V k r δ (o,i,j) * (f i*g j))]
  refine sum_congr rfl fun j _ => ?_
  rw [predict,sum_mul,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [discrepancy,gap,adjustment,independent,conditional,mul_div_assoc,map_mul]
  ring

end Model

namespace Model

def Accurate (k : ℕ) (r δ η : ℝ) :=
  ∑ z, testNorm k r (Q.discrepancy T P V k r δ z) ≤ η

theorem replace {η : ℝ} (h : Q.Accurate T P V k r δ η) (f : I → Direction)
    (g : J → Direction) (hK : 0 ≤ K) (hR : 0 ≤ R)
    (hf : ∀ i, testNorm k r (f i) ≤ K) (hg : ∀ j, testNorm k r (g j) ≤ R) :
    testNorm k r (Q.law (report P f * report V g) -
      Q.law (report T (Q.predict T P k r δ f) * report V g)) ≤ η*(K*R) := by
  rw [Q.identity]
  refine (map_sum_le_sum ..).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right h (mul_nonneg hK hR)))
  rw [sum_mul]
  exact sum_le_sum fun z _ => (map_mul_le_mul _ _ _).trans
    (mul_le_mul_of_nonneg_left ((map_mul_le_mul _ _ _).trans
      (mul_le_mul (hf _) (hg _) (apply_nonneg ..) hK)) (apply_nonneg ..))

end Model

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end
