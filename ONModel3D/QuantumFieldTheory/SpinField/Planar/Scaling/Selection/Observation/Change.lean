module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Response

/-! A real time shift is an exact joint change of test coordinates and
probe. The spatial pullback keeps disjoint supports for every invertible
linear map, in particular for rotations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation

open Critical Filter MeasureTheory QFTInfra.Foundation
open FirstZero.Ball (RealWord)
open Speed (spacing)

/-- Pull back every leg by the same linear change of variables. -/
def pull (A : Point 2 ≃L[ℝ] Point 2) (i : Separate.Test) : Separate.Test where
  n := i.n
  l := i.l
  f := fun j => SchwartzMap.compCLMOfContinuousLinearEquiv ℝ A (i.f j)
  compact := fun j => (i.compact j).comp_homeomorph A.toHomeomorph
  separate := by
    intro j k hjk
    exact (Disjoint.preimage A (i.separate hjk)).mono
      (tsupport_comp_subset_preimage ⇑(i.f j) A.continuous)
      (tsupport_comp_subset_preimage ⇑(i.f k) A.continuous)

theorem pull_replace (A : Point 2 ≃L[ℝ] Point 2) (i : Separate.Test) (j : Fin i.n) :
    pull A (replace i j) = replace (pull A i) j := by
  have he : (fun k => SchwartzMap.compCLMOfContinuousLinearEquiv ℝ A
      (Function.update i.f j (generator (i.f j)) k)) =
      Function.update (fun k => SchwartzMap.compCLMOfContinuousLinearEquiv ℝ A (i.f k)) j
        (generator (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ A (i.f j))) := by
    funext k
    by_cases h : k = j
    · subst k
      simp only [Function.update_self, generator_pull]
    · simp only [Function.update_of_ne h]
  unfold pull replace
  congr 1

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {n : ℕ} {t u : ℝ}

theorem rawWord_add (ν : ProbabilityMeasure (SpinConfiguration 2)) (hS : IsRawField S)
    (l : Fin n → Fin 2) (f : Fin n → RealTest) (t u : ℝ) :
    rawWord ν S (t + u) l f = ((spacing u).val ^ 3) ^ n *
      rawWord ν S t l (Dilation.probe (spacing u) ∘ f) := by
  have he (i : Fin 2) (g : RealTest) :
      Dilation.pull (spacing u) (componentTest (N := 2) i g) =
        componentTest (N := 2) i (Dilation.probe (spacing u) g) :=
    SchwartzMap.ext fun _ => rfl
  unfold rawWord sample
  simp only [spacing_add, Dilation.raw hS, he, Function.comp_apply,
    Finset.prod_mul_distrib, Fin.prod_const, integral_const_mul]

theorem word_add (hS : IsRawField S) (ht : 0 < probeNorm ν S p (spacing (t + u)))
    (l : Fin n → Fin 2) (f : Fin n → RealTest) :
    RealWord (law ν S (probeUnit ν S p) (spacing (t + u))) l f =
      RealWord (law ν S (probeUnit ν S (Dilation.probe (spacing u) p)) (spacing t))
        l (Dilation.probe (spacing u) ∘ f) := by
  have he : probeNorm ν S p (spacing (t + u)) = (spacing u).val ^ 3 *
      probeNorm ν S (Dilation.probe (spacing u) p) (spacing t) := by
    rw [spacing_add, Dilation.norm ν hS]
  have hp := pos_of_mul_pos_right (ht.trans_eq he) (pow_nonneg (spacing u).property.le _)
  rw [word_law ν hS, word_law ν hS, rawWord_add ν hS, ← mul_assoc, ← mul_pow]
  simp only [probeUnit, dite_eq_left ht, dite_eq_left hp]
  rw [he, mul_inv_rev, mul_assoc, inv_mul_cancel₀ (pow_ne_zero 3 (spacing u).property.ne'), mul_one]

theorem read_add (hS : IsRawField S) (ht : 0 < probeNorm ν S p (spacing (t + u)))
    (i : Separate.Test) :
    Separate.read i (law ν S (probeUnit ν S p) (spacing (t + u))) =
      Separate.read (pull (Dilation.space (spacing u)) i)
        (law ν S (probeUnit ν S (Dilation.probe (spacing u) p)) (spacing t)) :=
  word_add hS ht i.l i.f

/-- The same finite change of variables transports the response. -/
theorem response_add (hS : IsRawField S) (ht : 0 < probeNorm ν S p (spacing (t + u)))
    (i : Separate.Test) :
    response i p (law ν S (probeUnit ν S p) (spacing (t + u))) =
      response (pull (Dilation.space (spacing u)) i) (Dilation.probe (spacing u) p)
        (law ν S (probeUnit ν S (Dilation.probe (spacing u) p)) (spacing t)) := by
  have hp : 0 < probeNorm ν S (Dilation.probe (spacing u) p) (spacing t) := by
    rw [spacing_add, Dilation.norm ν hS] at ht
    exact pos_of_mul_pos_right ht (pow_nonneg (spacing u).property.le _)
  have hh : HasDerivAt (fun s => s + u) 1 t := (hasDerivAt_id' t).add_const u
  have hd := (hasDerivAt_read hS ht i).comp t hh
  rw [mul_one] at hd
  refine hd.unique ((hasDerivAt_read hS hp _).congr_of_eventuallyEq ?_)
  have hc : Continuous (fun s => probeNorm ν S p (spacing (s + u))) :=
    (continuous_probeNorm ν hS p).comp
    (continuous_spacing.comp (continuous_id'.add continuous_const))
  exact ((hc.tendsto t).eventually_const_lt ht).mono fun _ h => read_add hS h i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation
end
