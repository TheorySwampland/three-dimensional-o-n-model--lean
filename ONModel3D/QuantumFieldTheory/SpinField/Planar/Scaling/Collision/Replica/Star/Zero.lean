module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Star.Angle
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Mean.Zero
import Mathlib.MeasureTheory.Integral.Prod

/-! With both vertical doses zero the three factors are independent.
An isolated unit charge kills every off-diagonal two-point block. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Star

open MeasureTheory NonGaussian.Bridge StatisticalMechanics.PhaseDiagram
open XY (evaluation angleWeight coefficient fourier re im)

variable {I E : Type} [Fintype I] [Fintype E] (g : Graph I E)

private theorem common (P : XY.Charge I) (u : Circle) :
    (∫ x, re (P x * u) * angleWeight g.charge g.coupling 1 x ∂XY.product I) =
      coefficient g.charge g.coupling P * re u := by
  let W := angleWeight g.charge g.coupling 1
  have hi (f : Circle → ℝ) (hf : Continuous f) :
      Integrable (fun x => f (P x) * W x) (XY.product I) :=
    ((hf.comp (map_continuous P)).mul (XY.continuous_angleWeight _ _ _)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have he (x) : re (P x * u) * W x = re (P x) * W x * re u - im (P x) * W x * im u := by
    rw [XY.real_mul]
    ring
  change (∫ x, re (P x * u) * W x ∂XY.product I) = _
  simp_rw [he]
  rw [integral_sub ((hi re XY.continuous_re).mul_const _) ((hi im XY.continuous_im).mul_const _),
    integral_mul_const, integral_mul_const, show (∫ x, im (P x) * W x ∂XY.product I) = 0 from
      XY.imaginary_zero _ _ _, zero_mul, sub_zero]
  rfl

theorem average_zero (P Q T : XY.Charge I) :
    average g 0 0 (phase P Q T) =
      fourier g.charge g.coupling P * fourier g.charge g.coupling Q * fourier g.charge g.coupling T := by
  have hi : Integrable (fun z => re (phase P Q T z) * horizontal g z) (law I) :=
    ((XY.continuous_re.comp (continuous_phase P Q T)).mul
      (continuous_horizontal g)).integrable_of_hasCompactSupport (.of_compactSpace _)
  let F := XY.combined g.charge g.coupling Q T
  have hF : Integrable F ((XY.product I).prod (XY.product I)) :=
    F.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have he (s : Sample I) :
      (∫ x, re (phase P Q T (x,s)) * horizontal g (x,s) ∂XY.product I) =
        coefficient g.charge g.coupling P * F s := by
    simp only [phase, horizontal, ← mul_assoc _ _ (weight g s), integral_mul_const, common]
    rw [mul_assoc]
    rfl
  simp only [average, tilt_zero, mul_one, one_mul]
  rw [integral_prod_symm _ hi]
  simp_rw [he]
  rw [integral_const_mul, integral_prod _ hF]
  unfold F
  rw [XY.integral_combined]
  simp only [fourier, vacuum, Graph.weaken_one, div_eq_mul_inv]
  ring

theorem vacuum_zero :
    vacuum (star g 0 0 le_rfl le_rfl) 1 / vacuum g 1 ^ 3 = 1 := by
  have h := average_eq g 0 0 le_rfl le_rfl 1
  have he : (fun z => (1 : XY.Charge (Node × I)) (pack I z)) = phase 1 1 1 := by
    funext z
    simp [phase]
  rw [XY.fourier_one, mul_one, he, average_zero, XY.fourier_one, mul_one, mul_one] at h
  exact h

private def project (a : Node) (i : Node × I) : XY.Charge I :=
  if i.1 = a then evaluation i.2 else 1

omit [Fintype I] in
private theorem pack_project (i : Node × I) (z : Triple I) :
    pack I z i = phase (project none i) (project (some true) i) (project (some false) i) z := by
  rcases i with ⟨_ | (_ | _), i⟩ <;> simp [phase, project] <;> rfl

omit [Fintype I] in
private theorem pack_pair (i j : Node × I) :
    (fun z => (evaluation i / evaluation j) (pack I z)) =
      phase (project none i / project none j)
        (project (some true) i / project (some true) j)
        (project (some false) i / project (some false) j) := by
  funext z
  change pack I z i / pack I z j = _
  rw [pack_project, pack_project, phase, phase, mul_div_mul_comm, mul_div_mul_comm]
  rfl

theorem response_zero (i j : Node × I) :
    response (star g 0 0 le_rfl le_rfl) 1 i j =
      if i.1 = j.1 then response g 1 i.2 j.2 else 0 := by
  have h := average_eq g 0 0 le_rfl le_rfl (evaluation i / evaluation j)
  rw [vacuum_zero, one_mul, pack_pair, average_zero] at h
  rw [response_one, h]
  rcases i with ⟨_ | (_ | _), i⟩ <;> rcases j with ⟨_ | (_ | _), j⟩ <;>
    simp [project, XY.fourier_one, fourier_single]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Star
end
