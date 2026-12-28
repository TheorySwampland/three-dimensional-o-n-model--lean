module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Stencil

/-! Lattice summation by parts for an arbitrary signed magnetic word.
An axis displacement acts on exactly one spin site, even when that
site coincides with another one. Absolute summability justifies each
reindexing before the signed difference is taken. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate

open Critical NonGaussian MeasureTheory QFTInfra.Foundation
open StatisticalMechanics.Stiffness.Joint (coord coord_apply)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)
open Observation.Lattice (term)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n : ℕ}

def weight (ν : ProbabilityMeasure (SpinConfiguration 2)) (a : Spacing)
    (f : Fin n → RealTest) (x : Fin n → Site) : ℝ :=
  ∏ j, sampleCoeff ν a (f j) (x j)

def step (j : Fin n) (k : Fin 3) (d : ℤ) : Fin n → Site :=
  Pi.single j (Pi.single k d)

def displacement (ν : ProbabilityMeasure (SpinConfiguration 2)) (l : Fin n → Fin 2)
    (j : Fin n) (k : Fin 3) (x : Fin n → Site) : ℝ :=
  ((x j k : ℝ) / 2) *
    (spinMoment ν l (x + step j k 1) - spinMoment ν l (x + step j k (-1)))

def velocity (ν : ProbabilityMeasure (SpinConfiguration 2)) (l : Fin n → Fin 2)
    (x : Fin n → Site) : ℝ :=
  ∑ j, ∑ k, displacement ν l j k x

def transported (ν : ProbabilityMeasure (SpinConfiguration 2)) (a : Spacing)
    (l : Fin n → Fin 2) (f : Fin n → RealTest) : ℝ :=
  ∑' x, weight ν a f x * velocity ν l x

variable (l : Fin n → Fin 2) (f : Fin n → RealTest) (j : Fin n) (k : Fin 3)
    (hν : IsFreeBoundaryState betaChi ν) (a : Spacing)

theorem step_cancel (d : ℤ) (x : Fin n → Site) :
    latticePoint a.val ((x + step j k d) j) + (-(a.val * d)) • (Pi.single k 1 : Point 2) =
      latticePoint a.val (x j) := by
  funext i
  by_cases hi : i = k
  · subst i
    simp [step, latticePoint, mul_add]
  · simp [step, latticePoint, Pi.single_eq_of_ne hi]

private theorem hasSum_step (d : ℤ) :
    HasSum (fun x => a.val * (x j k : ℝ) * weight ν a f x * spinMoment ν l (x + step j k d))
      (slot l f j hν a (shift k (coord k (f j)) (-(a.val * d)))) := by
  let g := shift k (coord k (f j)) (-(a.val * d))
  have hs := (Equiv.addRight (step j k d)).hasSum_iff.mpr
    (summable_term l (Function.update f j g) ν a).hasSum
  apply hs.congr_fun
  intro x
  change _ = term ν a l (Function.update f j g) (x + step j k d)
  have he : (∏ r ∈ Finset.univ.erase j, sampleCoeff ν a (f r) ((x + step j k d) r)) =
      ∏ r ∈ Finset.univ.erase j, sampleCoeff ν a (f r) (x r) := by
    refine Finset.prod_congr rfl fun r hr => ?_
    simp [step, Pi.single_eq_of_ne (Finset.mem_erase.mp hr).1]
  rw [term_update, he, weight, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  simp only [g, sampleCoeff, shift_apply, step_cancel, coord_apply]
  simp only [latticePoint]
  ring

theorem hasSum_displacement :
    HasSum (fun x => weight ν a f x * displacement ν l j k x)
      (-slot l f j hν a (central a k (coord k (f j)))) := by
  have hs := ((hasSum_step l f j k hν a 1).sub (hasSum_step l f j k hν a (-1))).mul_left
    (2 * a.val)⁻¹
  simp only [Int.cast_one, Int.cast_neg, mul_one, mul_neg, neg_neg] at hs
  rw [central, map_smul, map_sub, smul_eq_mul, ← mul_neg, neg_sub]
  apply hs.congr_fun
  intro x
  have ha : 0 < a.val := a.property
  simp only [displacement]
  field_simp

theorem hasSum_velocity (hν : IsFreeBoundaryState betaChi ν) :
    HasSum (fun x => weight ν a f x * velocity ν l x) (variationAt ν a l f) := by
  have hs := hasSum_sum (s := Finset.univ) fun j _ =>
    hasSum_sum (s := Finset.univ) fun k _ => hasSum_displacement l f j k hν a
  simpa only [velocity, Finset.mul_sum, variationAt, ← slot_apply _ _ _ hν, stencil,
    map_neg, map_sum, Finset.sum_neg_distrib] using hs

theorem transported_eq (hν : IsFreeBoundaryState betaChi ν) :
    transported ν a l f = variationAt ν a l f :=
  (hasSum_velocity l f a hν).tsum_eq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate
end
