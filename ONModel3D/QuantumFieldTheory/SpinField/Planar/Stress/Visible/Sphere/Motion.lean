module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Sphere.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Dilation

/-! Push a magnetic word outside radius ρ to the half-space above ρ/2.
In the normalized inversion coordinates the special conformal path
is a straight translation of the points of the inner word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Sphere

open Critical Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Insertion.Radial
open scoped Topology InnerProductSpace ContDiff

open Stress.Geometry

variable {ρ Δ p : ℝ} {K : Kernel 2} {G : ScalarStressKernel 2 (Fin 2)}
    {c : Part} {a : Word} {m : ℕ}

/-- Actual exterior positions at radius ρ. -/
def exterior (ρ : ℝ) (a : Word) : Config 2 a.length := ρ • a.outer

/-- Special conformal motion at parameter -s/ρ on this exterior word. -/
def motion (ρ s : ℝ) (a : Word) : Config 2 a.length :=
  twist (exterior ρ a) 0 (-s / ρ)

/-- The magnetic weight on the same motion. -/
def weight (Δ ρ s : ℝ) (a : Word) : ℝ :=
  Insertion.Radial.multiplier Δ (exterior ρ a) 0 (-s / ρ)

theorem exterior_ne (hρ : 0 < ρ) (a : Word) (i : Fin a.length) : exterior ρ a i ≠ 0 :=
  smul_ne_zero hρ.ne' (inv_ne (a.nonzero i))

theorem exterior_distinct (hρ : 0 < ρ) (a : Word) : Function.Injective (exterior ρ a) :=
  fun _ _ h => a.outer_distinct (smul_right_injective _ hρ.ne' h)

theorem distinct_center (hρ : 0 < ρ) (a : Word) :
    Function.Injective (Gap.withCenter (exterior ρ a)) := by
  intro i j hij
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp only [Gap.withCenter, Fin.cons_zero, Fin.cons_succ] at hij ⊢
  · exact (exterior_ne hρ a _ hij.symm).elim
  · exact (exterior_ne hρ a _ hij).elim
  · exact congrArg Fin.succ (exterior_distinct hρ a hij)

theorem pole_eq (hρ : 0 < ρ) (a : Word) (s : ℝ) (i : Fin a.length) :
    pole (exterior ρ a i) 0 (-s / ρ) = ρ⁻¹ • (a.point i + s • axisTime) := by
  rw [pole, exterior, Pi.smul_apply, inv_scale hρ, Word.outer, Function.comp_apply,
    inv_twice, neg_div, neg_smul, sub_neg_eq_add, smul_add, smul_smul, div_eq_inv_mul]
  rfl

theorem motion_eq (hρ : 0 < ρ) (a : Word) (s : ℝ) (i : Fin a.length) :
    motion ρ s a i = ρ • inversion (a.point i + s • axisTime) := by
  rw [motion, twist, pole_eq hρ, inv_scale (inv_pos.mpr hρ), inv_inv]

@[simp] theorem motion_zero (ρ : ℝ) (a : Word) : motion ρ 0 a = exterior ρ a := by
  simp [motion]

theorem weight_zero (hρ : 0 < ρ) (a : Word) (Δ : ℝ) :
    weight Δ ρ 0 a = 1 := by
  simp only [weight, Insertion.Radial.multiplier, neg_zero, zero_div]
  exact Finset.prod_eq_one fun i _ => factor_zero Δ (exterior_ne hρ a i) 0

theorem motion_one (hρ : 0 < ρ) (a : Word) (i : Fin a.length) :
    motion ρ 1 a i = ρ • chart (a.point i) + (ρ / 2) • axisTime := by
  rw [motion_eq hρ, one_smul, chart, smul_sub, smul_smul, ← div_eq_mul_one_div,
    sub_add_cancel]

def push (hρ : 0 < ρ) (a : Word) : PlaneWord ρ where
  length := a.length
  label := a.label
  point := motion ρ 1 a
  distinct i j he := by
    rw [motion_one hρ, motion_one hρ] at he
    exact a.distinct (chart_injective (smul_right_injective _ hρ.ne' (add_right_cancel he)))
  above i := by
    rw [motion_one hρ, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      axisTime_zero, mul_one]
    exact lt_add_of_pos_left _ (mul_pos hρ (chart_positive (a.inside i)))

theorem weight_one (hρ : 0 < ρ) (a : Word) (Δ : ℝ) :
    weight Δ ρ 1 a = a.scale Δ / a.poleScale Δ := by
  rw [weight, Insertion.Radial.multiplier, Word.scale, Word.poleScale, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hp := radius_pos (a.nonzero i)
  have hv := radius_pos (shift_ne (a.inside i).ne)
  rw [factor, pole_eq hρ, one_smul, radius_smul (inv_pos.mpr hρ).le,
    exterior, Pi.smul_apply, radius_smul hρ.le, Word.outer, Function.comp_apply,
    inv_radius (a.nonzero i), Real.mul_rpow hρ.le (inv_pos.mpr hp).le,
    Real.rpow_neg (mul_pos (inv_pos.mpr hρ) hv).le,
    Real.mul_rpow (inv_pos.mpr hρ).le hv.le,
    Real.inv_rpow hρ.le, Real.inv_rpow hp.le]
  have h₁ := (Real.rpow_pos_of_pos hρ (2*Δ)).ne'
  have h₂ := (Real.rpow_pos_of_pos hp (2*Δ)).ne'
  have h₃ := (Real.rpow_pos_of_pos hv (2*Δ)).ne'
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Sphere
end
