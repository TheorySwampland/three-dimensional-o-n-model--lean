module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Flat.Basic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Radius
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.Linarith

/-! The rescaled cap mass removes the geometric scaling factor,
and stays bounded away from zero on the closed parameter interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere

open MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)

def flatMass (s : ℝ) : ℝ := ∫ x, flatWeight 0 s x

variable {s : ℝ}

theorem flatWeight_integrable (Δ : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
    Integrable (flatWeight Δ s) :=
  (smooth_flatWeight Δ hs.1).continuous.integrable_of_hasCompactSupport (flatWeight_compact Δ hs)

theorem capMass_scale (hs : s ∈ Ioc (0:ℝ) 1) :
    capMass s = s^(3/2:ℝ) * flatMass s := by
  let f := localWeight 0 s 0
  have h := Measure.integral_comp_smul_of_nonneg (volume : Measure (Point 2)) f (sqrt s)
    (hR := sqrt_nonneg _)
  have he : (fun x : Point 2 => f (sqrt s • x)) = flatWeight 0 s :=
    funext (localWeight_scale 0 hs.1)
  have hf : (∫ x, f x) = capMass s := by simp only [f,localWeight,capMass,sub_zero]
  have hd : Module.finrank ℝ (Point 2) = 3 := by simp [Point]
  have hp : (sqrt s)^3 = s^(3/2:ℝ) := by
    rw [sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hs.1.le]
    congr 1
    norm_num
  rw [he,hf,hd,hp,smul_eq_mul] at h
  change flatMass s = _ at h
  rw [h, ← mul_assoc, mul_inv_cancel₀ (rpow_pos_of_pos hs.1 _).ne', one_mul]

theorem flatMass_pos (hs : s ∈ Icc (0:ℝ) 1) : 0 < flatMass s := by
  refine integral_pos_of_integrable_nonneg_ne_zero (x := 0)
    (smooth_flatWeight 0 hs.1).continuous (flatWeight_integrable 0 hs)
    (flatWeight_nonneg 0 hs.1) ?_
  rw [flatWeight_origin]
  exact one_ne_zero

theorem flatMass_lower : ∃ c : ℝ, 0 < c ∧ ∀ s ∈ Icc (0:ℝ) 1, c ≤ flatMass s := by
  let f (x : Point 2) := weight 3 x * flatWeight 0 0 x
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have hc : Continuous f := (smooth_weight 3).continuous.mul (smooth_flatWeight 0 le_rfl).continuous
  have hi : Integrable f := hc.integrable_of_hasCompactSupport ((flatWeight_compact 0 h0).mul_left)
  have hn (x : Point 2) : 0 ≤ f x :=
    mul_nonneg (weight_pos 3 x).le (flatWeight_nonneg 0 le_rfl x)
  have hp : 0 < ∫ x, f x := by
    refine integral_pos_of_integrable_nonneg_ne_zero (x := 0) hc hi hn ?_
    change weight 3 (0:Point 2) * flatWeight 0 0 0 ≠ 0
    rw [flatWeight_origin,mul_one]
    exact (weight_pos 3 0).ne'
  refine ⟨∫ x, f x,hp,fun s hs => integral_mono hi (flatWeight_integrable 0 hs) ?_⟩
  intro x
  have hd : 1 ≤ 1+s*radius x^2/4 := le_add_of_nonneg_right
    (div_nonneg (mul_nonneg hs.1 (sq_nonneg _)) (by norm_num))
  have hu : 1+s*radius x^2/4 ≤ 1+radius x^2/4 := by
    linarith only [mul_le_mul_of_nonneg_right hs.2 (sq_nonneg (radius x))]
  have hw := Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hd) hu (by norm_num : -(3:ℝ) ≤ 0)
  have hg := smoothTransition.monotone
    (sub_le_sub_left (div_le_self (sq_nonneg (radius x)) hd) 1)
  simpa only [f,flatWeight,weight,Stress.Geometry.interaction_radius,sub_zero,zero_mul,zero_div,
    add_zero,one_rpow,one_mul,div_one] using
    mul_le_mul hw hg (smoothTransition.nonneg _) (Real.rpow_nonneg (zero_lt_one.trans_le hd).le _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere
end
