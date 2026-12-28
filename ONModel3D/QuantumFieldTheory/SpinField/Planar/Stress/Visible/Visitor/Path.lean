module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Flow

/-!
# Differentiating at arbitrary flow time

The paths need not stay inside the unit ball. At a regular time the
composition law reduces differentiation to the derivative at zero.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor

open Critical
open Critical.Interaction hiding radius
open QFTInfra.Foundation
open QFTInfra.CFT hiding special
open Insertion.Radial Filter MeasureTheory
open scoped Topology ContDiff

variable {m : ℕ} {F : Config 2 m → ℝ} {y : Config 2 m}

theorem twist_deriv_of_ne (hy : ∀ j, y j ≠ 0) (i : Fin 3) :
    HasDerivAt (twist y i) (special y i) 0 := by
  refine hasDerivAt_pi.mpr fun j => ?_
  have hp := hy j
  have hv : radius (pole (y j) i 0) ≠ 0 :=
    (Geometry.radius_pos (by simpa only [pole_zero] using inv_ne hp)).ne'
  have hd := (((radius_pole_deriv hp i).pow 2).inv (pow_ne_zero 2 hv)).smul
    (pole_deriv (y j) i)
  simp only [Pi.inv_apply, Pi.pow_apply, pole_zero, inv_radius hp, Nat.cast_ofNat,
    Nat.reduceSub, pow_one] at hd
  have hn := (Geometry.radius_pos hp).ne'
  convert hd using 1 <;> try rfl
  ext a
  simp only [special, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Pi.neg_apply,
    inversion, smul_eq_mul]
  field_simp
  ring

theorem multiplier_deriv_of_ne (Δ : ℝ) (hy : ∀ j, y j ≠ 0) (i : Fin 3) :
    HasDerivAt (Insertion.Radial.multiplier Δ y i) (specialCoefficient Δ y i) 0 := by
  have hd := HasDerivAt.finsetProd (u := Finset.univ) (fun j _ => factor_deriv Δ (hy j) i)
  unfold Insertion.Radial.multiplier specialCoefficient
  simpa only [Finset.prod_fn, factor_zero Δ (hy _) i, Finset.prod_const_one, one_smul,
    ← Finset.mul_sum] using hd

theorem act_deriv (Δ : ℝ) (i : Fin 3) (hF : DifferentiableAt ℝ F y)
    (hy : ∀ j, y j ≠ 0) :
    HasDerivAt (fun u => Insertion.Radial.multiplier Δ y i u * F (twist y i u))
      (act Δ i F y) 0 := by
  have he : HasFDerivAt F (fderiv ℝ F y) (twist y i 0) := by
    rw [twist_zero]
    exact hF.hasFDerivAt
  have hd := (multiplier_deriv_of_ne Δ hy i).mul
    (he.comp_hasDerivAt 0 (twist_deriv_of_ne hy i))
  simpa only [Function.comp_def, twist_zero, multiplier_zero_of_ne Δ hy, one_mul,
    act, add_comm] using! hd

theorem transport_deriv (Δ : ℝ) (i : Fin 3) {s ρ : ℝ}
    (hF : DifferentiableAt ℝ F (twist y i (-s/ρ)))
    (hpole : ∀ j, pole (y j) i (-s/ρ) ≠ 0) :
    HasDerivAt (fun u : ℝ => Insertion.Radial.multiplier Δ y i (-u/ρ) * F (twist y i (-u/ρ)))
      ((-ρ⁻¹) * Insertion.Radial.multiplier Δ y i (-s/ρ) * act Δ i F (twist y i (-s/ρ))) s := by
  let t := -s/ρ
  let g := fun u : ℝ => -u/ρ - t
  have hg : HasDerivAt g (-ρ⁻¹) s := by
    simpa only [g,Pi.neg_apply,neg_div,one_div] using!
      (((hasDerivAt_id' s).neg.div_const ρ).sub_const t)
  have hn : ∀ j, twist y i t j ≠ 0 := fun j => inv_ne (hpole j)
  have he : 0 = g s := (sub_self t).symm
  have hd := ((act_deriv Δ i hF hn).comp_of_eq s hg he).const_mul
    (Insertion.Radial.multiplier Δ y i t)
  convert hd using 1
  · funext u
    dsimp only [Function.comp_apply]
    rw [← mul_assoc, multiplier_add Δ hpole, twist_add]
    rw [show -s/ρ + g u = -u/ρ by unfold g t; ring]
  · unfold t
    ring

theorem power_deriv (Δ : ℝ) (i : Fin 3) (k : ℕ)
    {F : Config 2 m → ℝ} {y : Config 2 m} {s ρ : ℝ}
    (hF : AnalyticAt ℝ F (twist y i (-s/ρ)))
    (hpole : ∀ j, pole (y j) i (-s/ρ) ≠ 0) :
    HasDerivAt (fun u : ℝ => Insertion.Radial.multiplier Δ y i (-u/ρ) *
      power Δ i k F (twist y i (-u/ρ)))
      ((-ρ⁻¹) * Insertion.Radial.multiplier Δ y i (-s/ρ) *
        power Δ i (k+1) F (twist y i (-s/ρ))) s := by
  rw [power_succ]
  exact transport_deriv Δ i ((power_smooth Δ i k hF.contDiffAt).differentiableAt (by simp)) hpole

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor
end
