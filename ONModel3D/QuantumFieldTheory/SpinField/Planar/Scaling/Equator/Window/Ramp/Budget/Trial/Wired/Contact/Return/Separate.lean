module

public import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Independent
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Power

/-! A separated interaction factors all Fourier tests supported
on opposite sides. The sine term cancels before normalization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Contact.Return

open MeasureTheory StatisticalMechanics PhaseDiagram XY
open LayerBridge.Twist (integral_independent)

variable {I E : Type} {D : Finset I} {p r : Charge I} {χ : E → Charge I} {A B C : E → ℝ}

def Reads (D : Finset I) (p : Charge I) : Prop :=
  ∀ z w, (∀ i ∈ D, z i = w i) → p z = p w

theorem reads_one (D : Finset I) : Reads D 1 :=
  fun _ _ _ => rfl

variable [Fintype I] [Fintype E] [DecidableEq I]

omit [Fintype I] [DecidableEq I] in
private theorem same_weight (h : ∀ e, A e ≠ 0 → Reads D (χ e))
    (z w : I → Circle) (he : ∀ i ∈ D, z i = w i) :
    angleWeight χ A 1 z = angleWeight χ A 1 w := by
  unfold angleWeight
  refine congrArg Real.exp (Finset.sum_congr rfl fun e _ => ?_)
  by_cases hz : A e = 0
  · rw [hz, zero_mul, zero_mul]
  rw [h e hz z w he]

private theorem product (hD : ∀ e, B e ≠ 0 → Reads D (χ e))
    (hC : ∀ e, C e ≠ 0 → Reads Dᶜ (χ e)) (hp : Reads D p) (hr : Reads Dᶜ r)
    (f : Circle → ℝ) (hf : Continuous f) :
    (∫ z, (f (p z) * angleWeight χ B 1 z) * (f (r z) * angleWeight χ C 1 z)
      ∂XY.product I) = (∫ z, f (p z) * angleWeight χ B 1 z ∂XY.product I) *
        ∫ z, f (r z) * angleWeight χ C 1 z ∂XY.product I := by
  refine integral_independent (disjoint_compl_right (a := D))
    ((hf.comp (map_continuous p)).mul (continuous_angleWeight _ _ _))
    ((hf.comp (map_continuous r)).mul (continuous_angleWeight _ _ _)) ?_ ?_
  · intro z w he
    rw [hp z w he, same_weight hD z w he]
  · intro z w he
    rw [hr z w he, same_weight hC z w he]

private theorem separated (hD : ∀ e, B e ≠ 0 → Reads D (χ e))
    (hC : ∀ e, C e ≠ 0 → Reads Dᶜ (χ e)) (hp : Reads D p) (hr : Reads Dᶜ r) :
    coefficient χ (B+C) (p*r) = coefficient χ B p * coefficient χ C r := by
  have hw (z : I → Circle) : angleWeight χ (B+C) 1 z =
      angleWeight χ B 1 z * angleWeight χ C 1 z := by
    simp only [angleWeight, Pi.add_apply, add_mul, Finset.sum_add_distrib, Real.exp_add]
  let F (f : Circle → ℝ) (z : I → Circle) :=
    (f (p z) * angleWeight χ B 1 z) * (f (r z) * angleWeight χ C 1 z)
  have hi (f : Circle → ℝ) (hf : Continuous f) : Integrable (F f) (XY.product I) :=
    (((hf.comp (map_continuous p)).mul (continuous_angleWeight _ _ _)).mul
      ((hf.comp (map_continuous r)).mul (continuous_angleWeight _ _ _))).integrable_of_hasCompactSupport
        (.of_compactSpace _)
  have he (z) : XY.re ((p*r) z) * angleWeight χ (B+C) 1 z = F XY.re z - F XY.im z := by
    rw [hw, ContinuousMonoidHom.mul_apply, real_mul]
    unfold F
    ring
  rw [coefficient]
  simp only [he]
  rw [integral_sub (hi _ continuous_re) (hi _ continuous_im)]
  unfold F
  rw [product hD hC hp hr _ continuous_re, product hD hC hp hr _ continuous_im,
    imaginary_zero, zero_mul, sub_zero]
  rfl

private theorem split (hD : ∀ e, B e ≠ 0 → Reads D (χ e))
    (hC : ∀ e, C e ≠ 0 → Reads Dᶜ (χ e)) (hp : Reads D p) (hr : Reads Dᶜ r) :
    fourier χ (B+C) (p*r) = fourier χ B p * fourier χ C r := by
  have he := separated hD hC (reads_one _) (reads_one _)
  rw [one_mul,coefficient_one,coefficient_one,coefficient_one] at he
  rw [fourier,fourier,fourier,separated hD hC hp hr,he,div_mul_div_comm]

theorem separate (χ : E → Charge I) (A : E → ℝ)
    (h : ∀ e, Reads D (χ e) ∨ Reads Dᶜ (χ e)) (hp : Reads D p) (hr : Reads Dᶜ r) :
    fourier χ A (p*r) = fourier χ A p * fourier χ A r := by
  classical
  let B (e) := if Reads D (χ e) then A e else 0
  let C (e) := if Reads D (χ e) then 0 else A e
  have he : A = B+C := by
    funext e
    simp only [Pi.add_apply,B,C]
    split <;> simp
  have hD (e) (hne : B e ≠ 0) : Reads D (χ e) := by
    exact by_contra fun hh => hne (ite_eq_right hh)
  have hC (e) (hne : C e ≠ 0) : Reads Dᶜ (χ e) :=
    (h e).resolve_left fun hh => hne (ite_eq_left hh)
  have hl := split hD hC hp (reads_one _)
  have hu := split hD hC (reads_one _) hr
  rw [mul_one, fourier_one, mul_one] at hl
  rw [one_mul, fourier_one, one_mul] at hu
  rw [he, split hD hC hp hr, hl, hu]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Contact.Return
end
