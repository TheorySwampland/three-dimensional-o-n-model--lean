module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Word.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Magnetic.Mesh
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Sum

/-! Sample the two normalized profiles at spacing 1/(4R). Their
coefficients agree with the finite windows up to one fixed mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion

open Critical Filter MeasureTheory QFTInfra.Foundation NonGaussian StatisticalMechanics.PhaseDiagram
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (latticePoint coordinateFieldMirror coordinateFieldMirror_reflect_apply)
open QFTInfra.LatticeMaximalCorrelation (Normal axisReflection)
open Harmonic.Magnetic (mesh)

variable {S : LatticeFamily}

def step (j : ℕ) : Spacing := mesh (j + 2)

theorem step_mul (j : ℕ) : (step j).val * (4 * ((2 ^ j : ℕ) : ℝ)) = 1 := by
  change ((2 : ℝ) ^ (j + 2))⁻¹ * _ = _
  rw [Nat.cast_pow, Nat.cast_two, pow_add, show (2 : ℝ) ^ 2 = 4 by norm_num, mul_comm _ 4]
  exact inv_mul_cancel₀ (by positivity)

private theorem zoom_mul_step (d i : ℕ) :
    (zoom d).val * (step (i + d)).val = ((2 ^ i : ℕ) : ℝ)⁻¹ := by
  have h := step_mul (i + d)
  rw [Nat.cast_pow, Nat.cast_two, pow_add] at h
  rw [Nat.cast_pow, Nat.cast_two, ← mul_eq_one_iff_eq_inv₀ (by positivity)]
  change 4 * (2 : ℝ) ^ d * _ * _ = _
  exact (by ring : 4 * (2 : ℝ) ^ d * (step (i + d)).val * 2 ^ i =
    (step (i + d)).val * (4 * (2 ^ i * 2 ^ d))).trans h

theorem near_sample (d i : ℕ) (x : Site) :
    (step (i + d)).val ^ 3 * near d (latticePoint (step (i + d)).val x) =
      weight (2 ^ i) x / mass := by
  have he : (zoom d).val • latticePoint (step (i + d)).val x =
      latticePoint ((2 ^ i : ℕ) : ℝ)⁻¹ x := by
    funext k
    exact (mul_assoc _ _ (x k : ℝ)).symm.trans (congrArg (· * (x k : ℝ)) (zoom_mul_step d i))
  rw [near_apply, he, ← mul_assoc, ← mul_pow, mul_comm (step (i + d)).val,
    zoom_mul_step, weight, mul_div_assoc]

theorem far_sample (d j : ℕ) (x : Site) :
    far d (latticePoint (step j).val (axisReflection 0 (4 * ((2 ^ j : ℕ) : ℤ)) x)) =
      near d (latticePoint (step j).val x) := by
  rw [far_apply]
  congr 1
  funext k
  rw [coordinateFieldMirror_reflect_apply]
  by_cases hk : k = 0
  · subst k
    simp only [Pi.sub_apply, latticePoint, axisReflection, Function.update_self,
      target, Pi.single_eq_same, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast,
      ite_true, mul_sub, step_mul]
    ring
  · simp [hk, latticePoint, axisReflection, target]

private theorem magnetic_smear (hS : IsRawField S) (z : UnitFn) (a : Spacing)
    (σ : SpinConfiguration 2) (f : RealTest) (e : Site ≃ Site) {r : ℕ} (hr : 0 < r)
    (hf : ∀ x, a.val ^ 3 * f (latticePoint a.val (e x)) = weight r x / mass) :
    magnetic ((z a).val • S a σ) f =
      (((z a).val / mass : ℝ) : ℂ) * smear r (weight r) (σ ∘ e) := by
  have h := e.hasSum_iff.mpr (hasSum_magnetic hS z a σ f)
  have hs : HasSum (fun x : Site => (weight r x : ℂ) * (XY.point (σ (e x)) : ℂ))
      (smear r (weight r) (σ ∘ e)) := by
    apply hasSum_sum_of_ne_finset_zero
    intro x hx
    rw [(weight_window hr).outside x hx, Complex.ofReal_zero, zero_mul]
  apply h.unique
  apply (hs.mul_left _).congr_fun
  intro x
  rw [Function.comp_apply, mul_right_comm (a.val ^ 3), hf, Complex.ofReal_mul,
    Complex.ofReal_div, Complex.ofReal_div]
  ring

theorem magnetic_near (hS : IsRawField S) (z : UnitFn) (d i : ℕ) (σ : SpinConfiguration 2) :
    magnetic ((z (step (i + d))).val • S (step (i + d)) σ) (near d) =
      (((z (step (i + d))).val / mass : ℝ) : ℂ) * smear (2 ^ i) (weight (2 ^ i)) σ :=
  magnetic_smear hS z _ σ _ (Equiv.refl Site) (by positivity) (near_sample d i)

theorem magnetic_far (hS : IsRawField S) (z : UnitFn) (d i : ℕ) (σ : SpinConfiguration 2) :
    magnetic ((z (step (i + d))).val • S (step (i + d)) σ) (far d) =
      (((z (step (i + d))).val / mass : ℝ) : ℂ) *
        smear (2 ^ i) (weight (2 ^ i)) (σ ∘ axisReflection 0 (4 * ((2 ^ (i + d) : ℕ) : ℤ))) := by
  let e := axisReflection 0 (4 * ((2 ^ (i + d) : ℕ) : ℤ))
  have he : Function.Involutive e := by
    rw [show e = _ from (Normal.axis_mirror 0 _).symm]
    exact Normal.mirror_involutive _ _
  refine magnetic_smear hS z _ σ _ (he.toPerm e) (by positivity) fun x => ?_
  exact (congrArg ((step (i + d)).val ^ 3 * ·) (far_sample d (i + d) x)).trans
    (near_sample d i x)

/-- Exact equality before taking either limit. All four slots use the
same field multiplier and the same normalization of the plateau. -/
theorem moment_mesh (ν : State) (hS : IsRawField S) (z : UnitFn) (d i : ℕ) :
    (moment (law ν S z (step (i + d))) [near d, near d] [far d, far d]).re =
      ((z (step (i + d))).val / mass) ^ 4 * M ν (2 ^ i) (2 ^ (i + d)) (weight (2 ^ i)) := by
  let t := (z (step (i + d))).val / mass
  let u := smear (2 ^ i) (weight (2 ^ i))
  let e := axisReflection 0 (4 * ((2 ^ (i + d) : ℕ) : ℤ))
  have he : moment (law ν S z (step (i + d))) [near d, near d] [far d, far d] =
      ((t ^ 4 : ℝ) : ℂ) * ∫ σ, (u σ) ^ 2 * starRingEnd ℂ ((u (σ ∘ e)) ^ 2) ∂ν.toMeasure := by
    rw [moment, law, ProbabilityMeasure.toMeasure_map, integral_map
      (lattice_scaled hS z _).1.aemeasurable (continuous_word _ _).aestronglyMeasurable,
      ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      magnetic_near hS, magnetic_far hS, map_mul, map_pow, Complex.conj_ofReal,
      Complex.ofReal_pow, t, u, e]
    ring
  rw [he, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion
end
