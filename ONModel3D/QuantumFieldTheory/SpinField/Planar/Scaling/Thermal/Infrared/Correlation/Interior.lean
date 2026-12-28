module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Channel.Translate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Chord
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Profile

/-! Arbitrary interior doublets can be placed in the translated
configuration used in the angular projection formula. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Correlation

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Foundation Stress.Geometry
open Stress.Insertion
open Stress.Insertion.Radial hiding step
open Dose.Leg (Magnetic)
open Dose.Neutral.Dipole (plain traceAt pairAt vacuum shift)
open Stress.Fixed.Shell.Plane (radius_sub)
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Δ e a : ℝ} {u v : Config 2 2}

structure Small (u : Config 2 2) : Prop where
  good : Good u
  size : ∀ i, radius (u i) ≤ 1/4

def offset (u : Config 2 2) := (1/2:ℝ) • (u 0 - u 1)

def center (u : Config 2 2) := (1/2:ℝ) • (u 0 + u 1)

theorem offset_ne (hu : Small u) : offset u ≠ 0 :=
  smul_ne_zero (by norm_num : (1/2:ℝ) ≠ 0) (sub_ne_zero.mpr (hu.good.1.ne (by decide)))

theorem half_chord (hu : Small u) (x : Point 2) (hx : radius x ≤ 1/4) :
    radius ((1/2:ℝ) • (u 0 - x)) < 1/3 := by
  rw [radius_smul (by norm_num : (0:ℝ) ≤ 1/2)]
  have hr := radius_sub (u 0 - x) (-x)
  rw [sub_neg_eq_add,sub_add_cancel,radius_neg] at hr
  linarith only [hr,hx,hu.size 0]

theorem offset_lt (hu : Small u) : radius (offset u) < 1/3 :=
  half_chord hu _ (hu.size 1)

theorem center_lt (hu : Small u) : ‖center u‖ < 1/3 := by
  refine (Collision.norm_le_radius _).trans_lt ?_
  rw [interaction_radius,center,← sub_neg_eq_add]
  exact half_chord hu _ ((radius_neg _).trans_le (hu.size 1))

theorem endpoints (u : Config 2 2) :
    offset u + center u = u 0 ∧ -offset u + center u = u 1 := by
  unfold offset center
  constructor <;> module

theorem placement (hu : Small u) : Good (shift ![offset u,-offset u] (center u)) := by
  have he : shift ![offset u,-offset u] (center u) = u := by
    funext i
    fin_cases i
    · exact (endpoints u).1
    exact (endpoints u).2
  exact he.symm ▸ hu.good

theorem centered (h : Dose.Leg.Geometry K Δ) (h₀ : Pair.UnitVacuum K Δ)
    (hW : Spin.Sector (Pair.centered K Δ)) (he : 1 ≤ e) (he' : e < 3)
    (hf : Channel.Floor K Δ e) (hu : Small u) :
    Energy.cut h.conformal h.bounded e (pairAt K Δ (u 0) (u 1)) =
      (radius (offset u))^e • Channel.ground h e := by
  have hp := Channel.project_pair h h₀ hW he he' hf (offset_ne hu)
    (offset_lt hu) (center_lt hu) (placement hu)
  rwa [(endpoints u).1,(endpoints u).2] at hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Correlation
end
