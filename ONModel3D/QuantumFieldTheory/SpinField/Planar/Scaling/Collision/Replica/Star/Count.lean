module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Star.Zero
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Series.Reading

/-! A vertical edge increments two lists: the central one and the
conjugated list on its own leaf. Both leaves can carry arbitrary
external charges before either interaction is expanded. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Star

open NonGaussian.Bridge StatisticalMechanics.PhaseDiagram
open XY.Current (monomial monomial_apply)
open XY (evaluation)

variable {I E : Type} [Fintype I]

def marks (p n s t h l : I → ℕ) : Triple I → Circle :=
  phase (monomial evaluation p / monomial evaluation n)
    (monomial evaluation t / monomial evaluation s) (monomial evaluation l / monomial evaluation h)

theorem continuous_marks (p n s t h l : I → ℕ) : Continuous (marks p n s t h l) :=
  continuous_phase _ _ _

private theorem mono_layers (x y z : I → ℕ) (a : Triple I) :
    monomial evaluation (layers x y z) (pack I a) =
      monomial evaluation x a.1 * (monomial evaluation y a.2.1 * monomial evaluation z a.2.2) := by
  simp only [monomial_apply, Fintype.prod_prod_type, Fintype.prod_option, Fintype.prod_bool]
  rfl

theorem pack_marks (p n s t h l : I → ℕ) :
    (fun a => (monomial evaluation (layers p t l) / monomial evaluation (layers n s h))
      (pack I a)) = marks p n s t h l := by
  funext a
  change monomial evaluation (layers p t l) (pack I a) /
    monomial evaluation (layers n s h) (pack I a) = _
  rw [mono_layers, mono_layers, mul_div_mul_comm, mul_div_mul_comm]
  rfl

theorem marks_left (p n s t h l c d : I → ℕ) (z : Triple I) :
    marks (p+c) (n+d) (s+c) (t+d) h l z =
      marks p n s t h l z * (monomial evaluation c / monomial evaluation d) (z.1 / z.2.1) := by
  have he (p n s t : I → ℕ) : marks p n s t h l z =
      pairPhase p n s t (z.1,z.2.1) * (monomial evaluation l / monomial evaluation h) z.2.2 :=
    (mul_assoc _ _ _).symm
  rw [he, he, pairPhase_add, mul_right_comm]

theorem marks_right (p n s t h l a b : I → ℕ) (z : Triple I) :
    marks (p+a) (n+b) s t (h+a) (l+b) z =
      marks p n s t h l z * (monomial evaluation a / monomial evaluation b) (z.1 / z.2.2) := by
  have he (p n h l : I → ℕ) : marks p n s t h l z =
      (monomial evaluation t / monomial evaluation s) z.2.1 * pairPhase p n h l (z.1,z.2.2) :=
    mul_left_comm _ _ _
  rw [he, he, pairPhase_add, mul_assoc]

variable [Fintype E] (g : Graph I E)

theorem reading_eq (v w : I → ℝ) (hv : 0 ≤ v) (hw : 0 ≤ w) (p n s t h l : I → ℕ) :
    reading g v w hv hw p n s t h l = average g v w (marks p n s t h l) := by
  rw [reading, Sector.residual_one, average_eq, pack_marks]

theorem marks_zero (p n s t h l : I → ℕ) :
    average g 0 0 (marks p n s t h l) =
      Sector.residual g 1 p n * Sector.residual g 1 s t * Sector.residual g 1 h l := by
  rw [marks, average_zero, Sector.residual_comm g 1 s t, Sector.residual_comm g 1 h l,
    Sector.residual_one, Sector.residual_one, Sector.residual_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Star
end
