module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Same.Tail

/-! Arclength on the incident ray supplies its sine projection in
the equal-radius force integral. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed

open MeasureTheory Real Filter Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open scoped Topology

namespace Same

open Quiet.Chord (joined joined_measurableSet)
open UniqueCFT.Entropy.Sweep.Shoulder (left point rise)

open UniqueCFT.Entropy.Sweep.Shoulder (left_measurableSet point_rise rise_nonneg)

variable {S : Finset Sweep.Site → ℝ} {M a b u v r X d : ℝ}

open UniqueCFT.Entropy.Sweep.Shoulder.Corner (side_change)
open UniqueCFT.Entropy.Sweep.Shoulder.Fillet (UnitForce axis_angle_small axis_angle_sin)

theorem ray (hf : Inner.FlipInvariant S) (hi : UnitForce S (1/2)) (hr : 0 < r)
    (ha : a ∈ Ioc (0:ℝ) (1/2)) (hab : a+b ∈ Ioc (0:ℝ) (1/2))
    (he : ∀ x : ℝ, 0 ≤ x → reading S r r a b (rise r a + x*sin a) =
      TwoSided.pressure S (left r (a+b)) (x : ℂ)) :
    IntegrableOn (reading S r r a b) (Ioi (rise r a)) ∧
      (∫ y in Ioi (rise r a), reading S r r a b y) = sin a * Radial.Arc.c S r (a+b) := by
  let f (x : ℝ) := rise r a + sin a*x
  have hp := axis_angle_sin ha
  have hm : StrictMono f := fun _ _ h => add_lt_add_right (mul_lt_mul_of_pos_left h hp) _
  have hu : f '' Ioi 0 = Ioi (rise r a) := by
    ext y
    refine ⟨?_,fun hy => ⟨(y-rise r a)/sin a, div_pos (sub_pos.mpr hy) hp,?_⟩⟩
    · rintro ⟨x,hx,rfl⟩
      exact lt_add_of_pos_right _ (mul_pos hp hx)
    unfold f
    rw [mul_div_cancel₀ _ hp.ne',add_sub_cancel]
  have hd (x : ℝ) (_ : x ∈ Ioi (0:ℝ)) : HasDerivWithinAt f (sin a) (Ioi 0) x := by
    have hh := (((hasDerivAt_id' x).const_mul (sin a)).const_add (rise r a))
    rw [mul_one] at hh
    exact hh.hasDerivWithinAt
  have ht : EqOn (fun x => |sin a| • reading S r r a b (f x))
      (fun x : ℝ => sin a * TwoSided.pressure S (left r (a+b)) (x : ℂ)) (Ioi 0) :=
    fun x hx => by
      dsimp only [f]
      rw [smul_eq_mul,abs_of_pos hp,mul_comm (sin a) x,he x (le_of_lt hx)]
  have h₁ := (side_change hf ⟨hab.1,axis_angle_small hab⟩ r).1.mp
    ((hi r hr (a+b) hab).1.mono_set (Ioi_subset_Ioi (rise_nonneg hr.le _)))
  have h₂ : IntegrableOn (fun x : ℝ => TwoSided.pressure S (left r (a+b)) (x : ℂ))
      (Ioi 0) :=
    (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (axis_angle_sin hab).ne') _).mp h₁
  rw [← hu,integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hd
    hm.injective.injOn,integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd
    hm.injective.injOn,setIntegral_congr_fun measurableSet_Ioi ht,integral_const_mul]
  exact ⟨(integrableOn_congr_fun ht measurableSet_Ioi).mpr (h₂.const_mul _),rfl⟩

end Same

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed
end
