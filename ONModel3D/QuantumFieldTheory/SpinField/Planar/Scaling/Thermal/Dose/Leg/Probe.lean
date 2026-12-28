module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Dipole

/-! Specialize one local scalar identity to the transverse
equality and the signed collinear answers at integer times. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg

open Critical
open Critical.Interaction hiding radius
open Filter MeasureTheory Stress
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Insertion.Radial hiding step
open Stress.Fusion.Odd
open Stress.Geometry
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Δ t : ℝ} {x y : Magnetic K Δ} {i j k : Fin 3}

open Neutral.Angular (step step_limit)

variable {a c : ℝ}

theorem cross_radius (hij : i ≠ j) (t : ℝ) :
    radius (inversion (location i) - t • location j) =
      radius (inversion (location i) - t • (-location j)) := by
  unfold radius
  congr 1
  refine Finset.sum_congr rfl ?_
  intro l _
  by_cases hl : l = i
  · subst l
    simp [location,axis,Pi.single_eq_of_ne hij]
  simp [inversion,location,axis,Pi.single_eq_of_ne hl]

variable (h : Geometry K Δ)
include h

theorem Dipole.balanced (hx : Dipole i x c a) (hij : i ≠ j) : Balanced j x := by
  filter_upwards [hx.read h j true,hx.read h j false,Layer.eventually_unit] with t hp hm ht
  apply mul_left_cancel₀ (inv_ne_zero (Real.rpow_pos_of_pos ht.1 Δ).ne')
  rw [← real_inner_smul_right,← real_inner_smul_right]
  exact hp.trans ((congrArg (fun r => c * (radius (location i) * r)^a)
    (cross_radius hij t)).trans hm.symm)

theorem Dipole.collinear (hx : Dipole i x c a) (b : Bool) :
    ∀ᶠ n : ℕ in atTop,
      (step (n-1)^Δ)⁻¹ * ⟪x,flow (magneticExtension K) Δ (step (n-1))
        (pole K Δ (signed b (location i)))⟫_ℝ =
      Neutral.Angular.response c a (signed b (step n)) := by
  have hs := step_limit.comp (tendsto_sub_atTop_nat 1)
  filter_upwards [hs.eventually (hx.read h i b),eventually_ge_atTop 1] with n hn h₁
  simp only [Function.comp_apply] at hn
  rw [normalized,smul_apply,real_inner_smul_right,
    (Leg.collinear (pole_ne i) (pole_inside i) (step_unit (n-1)) b).2.2,
    mul_inv_cancel_left₀ (radius_pos (pole_ne i)).ne',reserve_radius i n h₁] at hn
  exact hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg
end
