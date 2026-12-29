module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Stencil
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Force

/-! Move the lattice difference from each transported test to its
marked spin in the word. At coincident sites only the marked copy
moves. Both reindexed series converge absolutely. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special

open Critical NonGaussian MeasureTheory QFTInfra.Foundation
open Selection Observation Observation.Estimate
open Trace.Motion (special)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)
open Observation.Lattice (term)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n : ℕ}

def velocity (ν : ProbabilityMeasure (SpinConfiguration 2)) (a : Spacing)
    (l : Fin n → Fin 2) (x : Fin n → Site) : ℝ :=
  ∑ i, ∑ j, special.field (latticePoint a.val (x i)) j / (2 * a.val) * Ward.jump ν l x i j

def transported (ν : ProbabilityMeasure (SpinConfiguration 2)) (a : Spacing)
    (l : Fin n → Fin 2) (f : Fin n → RealTest) : ℝ :=
  ∑' x, Estimate.weight ν a f x * velocity ν a l x

variable (l : Fin n → Fin 2) (f : Fin n → RealTest) (j : Fin n) (k : Fin 3)
    (hν : IsFreeBoundaryState betaChi ν) (a : Spacing)

private theorem hasSum_step (d : ℤ) :
    HasSum (fun x => special.field (latticePoint a.val (x j)) k * Estimate.weight ν a f x * spinMoment ν l (x + step j k d))
      (slot l f j hν a (shift k (quadratic k (f j)) (-(a.val * d)))) := by
  let g := shift k (quadratic k (f j)) (-(a.val * d))
  have hs := (Equiv.addRight (step j k d)).hasSum_iff.mpr
    (summable_term l (Function.update f j g) ν a).hasSum
  apply hs.congr_fun
  intro x
  change _ = term ν a l (Function.update f j g) (x + step j k d)
  have he : (∏ r ∈ Finset.univ.erase j, sampleCoeff ν a (f r) ((x + step j k d) r)) =
      ∏ r ∈ Finset.univ.erase j, sampleCoeff ν a (f r) (x r) := by
    refine Finset.prod_congr rfl fun r hr => ?_
    simp [step, Pi.single_eq_of_ne (Finset.mem_erase.mp hr).1]
  rw [term_update, he, Estimate.weight, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  simp only [g, sampleCoeff, shift_apply, step_cancel, quadratic_apply]
  ring

theorem hasSum_displacement :
    HasSum (fun x => Estimate.weight ν a f x *
      (special.field (latticePoint a.val (x j)) k / (2 * a.val) * Ward.jump ν l x j k))
      (-slot l f j hν a (central a k (quadratic k (f j)))) := by
  have hs := ((hasSum_step l f j k hν a 1).sub (hasSum_step l f j k hν a (-1))).mul_left
    (2 * a.val)⁻¹
  simp only [Int.cast_one, Int.cast_neg, mul_one, mul_neg, neg_neg] at hs
  rw [central, map_smul, map_sub, smul_eq_mul, ← mul_neg, neg_sub]
  apply hs.congr_fun
  intro x
  have ha : 0 < a.val := a.property
  simp only [Ward.jump]
  field_simp

theorem hasSum_velocity (hν : IsFreeBoundaryState betaChi ν) :
    HasSum (fun x => Estimate.weight ν a f x * velocity ν a l x) (variationAt ν a l f) := by
  have hs := hasSum_sum (s := Finset.univ) fun j _ =>
    hasSum_sum (s := Finset.univ) fun k _ => hasSum_displacement l f j k hν a
  simpa only [velocity, Finset.mul_sum, variationAt, ← slot_apply _ _ _ hν, stencil,
    map_neg, map_sum, Finset.sum_neg_distrib] using hs

theorem transported_eq (hν : IsFreeBoundaryState betaChi ν) :
    transported ν a l f = variationAt ν a l f :=
  (hasSum_velocity l f a hν).tsum_eq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special
end
