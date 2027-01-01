module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Continuity.Active

/-! Joint measurability of the time, curvature, path parameter and spatial variable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Lattice

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Profile.Insertion (Frame)
open Critical Motion
open scoped Topology

open NonGaussian Stress.Fixed
open Equator.Quiet.Profile.Insertion (cut cut_smooth cut_compact)
abbrev Inputs := ((ℝ × ℝ) × ℝ) × Point 2

theorem length_parameter :
    Measurable (fun v : Inputs × Point 2 => lengthLog v.1.1.1.1 v.1.1.1.2 v.1.2 v.1.1.2 v.2) := by
  simp only [lengthLog, U, D, Q, quadratic_dot, dotProduct]
  fun_prop

theorem direction_parameter (h : ℝ) :
    Measurable (fun v : Inputs × Point 2 => direction v.1.1.1.1 v.1.1.1.2 h v.1.2 v.1.1.2 v.2) := by
  refine (Insertion.kernel_measurable h).comp (f := fun v : Inputs × Point 2 =>
    path (atPoint v.1.1.1.2 v.1.2) ((chartScale v.1.1.1.1 v.1.1.1.2 v.1.2)⁻¹ • v.2) (-v.1.1.2) - atPoint v.1.1.1.2 v.1.2) ?_
  simp only [path, atPoint, chartScale, shiftTime, Motion.denominator, D, Q, quadratic_dot, dotProduct]
  fun_prop

variable {h n : ℝ} {F : Frame} {w : Window}

theorem outer_parameter (n : ℝ) :
    Measurable (fun v : Inputs => outer v.1.1.1 v.1.1.2 n v.2 v.1.2) := by
  have hm := (Cap.window_smooth n).continuous.measurable
  simp only [outer, atPoint, Motion.J, probeFactor, Motion.multiplier, chartScale, shiftTime, D, Q,
    Motion.denominator, quadratic_dot, dotProduct]
  fun_prop

theorem coefficient_parameter (w : Window) (ε : ℝ) (y : Point 2) :
    Measurable (fun v : Inputs => coefficient w v.1.1.1 v.1.1.2 ε v.2 v.1.2 y) := by
  have hm := smoothTransition.continuous.measurable
  simp only [coefficient, movingGate, lengthLog, U, b, D, Q, quadratic_dot, dotProduct]
  fun_prop

theorem measured_term (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ)
    (hA : IsBoundedObservable F.A) (hf : 0 < w.f) (hn : 0 ≤ n)
    (hh : 0 < h) (hd : h ≤ exp (-n)) (ε : ℝ) (z : Site) :
    Measurable (fun v : Inputs =>
      outer v.1.1.1 v.1.1.2 n v.2 v.1.2 * coefficient w v.1.1.1 v.1.1.2 ε v.2 v.1.2 (F.position z) *
        drive F w v.1.1.1 v.1.1.2 h v.2 v.1.2 z) := by
  let G (v : Inputs) := outer v.1.1.1 v.1.1.2 n v.2 v.1.2 * coefficient w v.1.1.1 v.1.1.2 ε v.2 v.1.2 (F.position z)
  have hG : Measurable G :=
    (outer_parameter n).mul (coefficient_parameter w ε (F.position z))
  have hL : Measurable (Function.uncurry (fun v : Inputs => lengthLog v.1.1.1 v.1.1.2 v.2 v.1.2)) :=
    length_parameter
  have hV : Measurable (Function.uncurry (fun v : Inputs => direction v.1.1.1 v.1.1.2 h v.2 v.1.2)) :=
    direction_parameter h
  unfold drive
  refine joint_response hν hρ hA (cut_smooth w.f).continuous (cut_compact hf)
    hG hL hV ?_ w.u w.v z
  intro v hv
  have hp : Cap.window n (atPoint v.1.1.2 v.2) ≠ 0 :=
    fun he => hv (by simp only [G, outer, he, zero_mul])
  exact ⟨(length_smooth v.1.1.1 (active_positive hp).le v.2 v.1.2).continuous,
    (direction_smooth v.1.1.1 v.1.1.2 v.2 v.1.2 hh ((active_gap hn hd hp).le)).continuous⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Lattice
end
