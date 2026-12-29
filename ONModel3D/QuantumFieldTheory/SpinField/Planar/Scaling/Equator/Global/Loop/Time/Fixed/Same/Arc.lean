module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Same.Ray
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Radial.Cut
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! On a single circle, reflection around the bisector identifies
both arc pressures with the first incident projection. -/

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

open UniqueCFT.Entropy.Sweep.Shoulder.Fillet (UnitForce rise_integral)
open Radial (bend)

theorem arc (hs : StripEntropy S M) (hf : Inner.FlipInvariant S) (hr : 0 < r)
    (ha : a ∈ Ioc (0:ℝ) (1/2)) (hb : 0 < b) (hab : a+b ≤ 1/2)
    (he : ∀ θ ∈ Icc 0 a, reading S r r a b (rise r θ) = Radial.Arc.p S r (a+b) (b+θ)) :
    IntegrableOn (reading S r r a b) (Ioc 0 (rise r a)) ∧
      (∫ y in Ioc 0 (rise r a), reading S r r a b y) =
        r * bend (Radial.Arc.p S r (a+b)) a := by
  have hi : IntegrableOn (reading S r r a b) (Ioc 0 (rise r a)) :=
    Integrable.of_bound (measurable_reading S measurable_const measurable_const
      measurable_const measurable_const measurable_id').aestronglyMeasurable M
      (.of_forall fun _ => by rw [Real.norm_eq_abs]; exact TwoSided.pressure_bound hs.site _ _)
  refine ⟨hi,?_⟩
  have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := a)
    (fun θ => sin (a-θ)*Radial.Arc.p S r (a+b) θ) a
  rw [sub_zero,sub_self] at h
  rw [(rise_integral hr ha _).2,bend,← h,intervalIntegral.integral_of_le ha.1.le,
    ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro θ hθ
  have hh := Radial.arc_reflect hf hr ⟨add_pos ha.1 hb,hab⟩ (b+θ)
    ⟨(add_pos hb hθ.1).le,by linarith only [hθ.2]⟩
  rw [show a+b-(b+θ) = a-θ by ring] at hh
  dsimp only
  rw [he θ (Ioc_subset_Icc_self hθ),hh,sub_sub_cancel,mul_assoc]

end Same

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed
end
