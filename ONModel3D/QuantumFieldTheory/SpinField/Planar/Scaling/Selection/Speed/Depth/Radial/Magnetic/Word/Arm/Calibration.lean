module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Arm.Algebra
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Calibration

/-! The conditional quotient and the separately calibrated square root
preserve directional grading. All substitutions are formal at a fixed
degree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Arm

open Module Meet.Weight WordJet PowerSeries Finset
open Selection.Path.Series

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {k : ℕ}
    {p q : X → Direction} {ι : Type*} {s : Finset ι} {f : ι → X → Direction}

namespace Graded

theorem subst (h : Graded p) (hz : ∀ x, constantCoeff (p x) = 0)
    (g : Direction) : Graded (fun x => g.subst (p x)) := by
  intro k
  let f := fun i x => C (coeff i g) * p x ^ i
  have hg : Graded (fun x => ∑ i ∈ range (k+1), f i x) :=
    sum (f := f) fun i _ => (constant _).mul (h.pow i)
  obtain ⟨u,hu⟩ := hg k
  refine ⟨u,fun x => ?_⟩
  rw [hu,coeff_subst' (HasSubst.of_constantCoeff_zero' (hz x)),map_sum]
  have hs : Function.support (fun i : ℕ => coeff i g • coeff k ((p x)^i)) ⊆ ↑(range (k+1)) := by
    intro i hi
    apply mem_range_succ_iff.mpr
    by_contra! hki
    have he : coeff k ((p x)^i) = 0 := coeff_of_lt_order k
      ((Nat.cast_lt.mpr hki).trans_le (le_order_pow_of_constantCoeff_eq_zero i (hz x)))
    exact hi (by simp only [he,smul_zero])
  rw [finsum_eq_sum_of_support_subset _ hs]
  simp only [f,coeff_C_mul,smul_eq_mul]

/-- The value at zero determines whether this formal inverse is a unit
at every direction, or is the zero series at every direction. -/
theorem inv (h : Graded p) : Graded (fun x => (p x)⁻¹) := by
  let a := constantCoeff (p 0)
  by_cases ha : a = 0
  · have hz (x) : (p x)⁻¹ = 0 := PowerSeries.inv_eq_zero.mpr ((h.fixed x).trans ha)
    simp only [hz]
    exact zero
  let f : Direction := C a + PowerSeries.X
  let u := fun x => p x - C a
  have hu (x) : constantCoeff (u x) = 0 := by
    rw [show u x = p x - C a from rfl,map_sub,constantCoeff_C,h.fixed x]
    exact sub_self _
  have hf : constantCoeff f ≠ 0 := by simpa only [f,map_add,constantCoeff_C,constantCoeff_X,add_zero] using ha
  have he (x) : (p x)⁻¹ = (f⁻¹).subst (u x) := by
    have hm : HasSubst (u x) := HasSubst.of_constantCoeff_zero' (hu x)
    have hx : f.subst (u x) = p x := by
      rw [show f = C a + PowerSeries.X from rfl,subst_add hm,subst_C,subst_X hm]
      change C a + (p x - C a) = p x
      exact add_sub_cancel _ _
    refine (PowerSeries.inv_eq_iff_mul_eq_one (show constantCoeff (p x) ≠ 0 by
      rw [h.fixed x]; exact ha)).mpr ?_
    rw [← hx,← subst_mul hm,PowerSeries.inv_mul_cancel _ hf,← coe_substAlgHom hm,map_one]
  simp only [he]
  exact (h.sub (constant a)).subst hu _

theorem root (h : Graded p) (hz : ∀ x, coeff 0 (p x) = 1) :
    Graded (fun x => referenceRoot (p x)) := by
  refine (h.sub one).subst (fun x => ?_) _
  rw [map_sub,← coeff_zero_eq_constantCoeff_apply,hz x,map_one,sub_self]

theorem forecast (w : X → Input) (hd : Graded (fun x => (w x).density))
    (hu : Graded (fun x => (w x).pair)) (hn : Graded (fun x => (w x).marked)) :
    Graded (fun x => (w x).forecast.f) :=
  (hd.mul (hu.root (fun x => (w x).pair_zero))).inv.mul hn

end Graded

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Arm
end
