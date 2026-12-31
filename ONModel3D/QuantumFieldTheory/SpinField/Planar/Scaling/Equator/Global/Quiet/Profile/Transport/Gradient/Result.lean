module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Gradient.Value
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Realize both off-grid inputs on the same puncture interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Gradient

open Critical NonGaussian Filter MeasureTheory StatisticalMechanics Real Set
open Stress.Fixed
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Selection.Speed (spacing)
open OrderedPhase.Wick (axisDerivative)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative tsupport_axisDerivative_subset)
open Insertion (Frame kernel kernel_smooth kernel_compact kernel_zero PositiveSource Pricing expense)
open scoped Topology ContDiff

variable {F : Frame} {ρ B C K : ℝ} {x y : Point 2} {i : Fin 3}
    {z : Site} {D : Finset Site}
open Selection.Observation.Estimate.Single (spin)
open Insertion (Rate rate)
open Equator.Window.Ramp.Budget.Plan.Scale (State leg leg_pos)
variable {ν : State} {u M : ℝ} {n : ℕ} {f : Point 2 → ℝ}

open Price (Paid)
open Frame (transferCost transferCost_pos)

variable {P : Pricing F.ν B} {d L U p : ℝ} {s : ℕ} {X : Observable}

open Gap.Screen.Positive.Exterior (moved_box)

theorem region_covers (h : F.Ready P d) (hx : ‖x‖ ≤ F.ρ) (z : Site) :
    F.Covers (x+F.position z) (F.region z d) := by
  have he : 4*F.ρ ≤ 8*d := by linarith only [h.radius,h.room,h.smooth]
  exact fun w hw => moved_box z (Nat.ceil_mono (mul_le_mul_of_nonneg_right he
    (exp_pos _).le)) (covers h.large hx z w hw)

theorem derivative_input (h : F.Ready P (U*F.ρ)) (hc : Pressure F.ν B i C n)
    (hw : Walls F.ν M L) (hm : M ≤ U) (hn : n ≤ radius F) (hx : ‖x‖ ≤ F.ρ) :
    Input F P (derivative F x i) 4 (7/4) U C (L*size i) := by
  have hρ := h.smooth
  have he : 4*F.ρ ≤ 1 := by linarith only [h.radius,h.room,h.small,hρ]
  have hl (u : ℝ) (hu : u ∈ Icc (U*F.ρ) 1) := hw.price rfl h.time hρ h.large
    ⟨h.positive.trans_le hu.1,hu.2⟩ ((mul_le_mul_of_nonneg_right hm hρ.le).trans hu.1)
  refine ⟨by constructor <;> norm_num,by norm_num,hc.positive,mul_pos hw.positive (size_pos i),
    h,bounded hρ (covers_origin h.large hx) i,?_,fun u hu => (hl u hu).2 x hx i,?_,?_⟩
  · have hr := (hl _ ⟨le_rfl,by linarith only [h.small]⟩).1
    exact support hρ (fun w h' => Cut.box_subset hr (covers_origin h.large hx w h')) i
  · intro z
    rw [shifted hρ]
    exact support hρ (region_covers h hx z) i
  intro g hg z D hd
  rw [shifted hρ]
  exact hc.window rfl hρ he h.large hn hg hx (z := z) (fun w hw => hd (region_covers h hx z w hw))

theorem point_input (h : F.Ready P (U*F.ρ)) (hc : Value F.ν B C n)
    (hm : 2*P.U ≤ U) (hn : n ≤ radius F) (hx : ‖x‖ ≤ F.ρ) :
    Input F P (F.point x) 3 (3/4) U C P.K := by
  have hρ := h.smooth
  have he : 4*F.ρ ≤ 1 := by linarith only [h.radius,h.room,h.small,hρ]
  have hl (u : ℝ) (hu : u ∈ Icc (U*F.ρ) 1) := P.spin.compare rfl h.time hρ
    (mul_pos two_pos hρ) (by linarith only [h.large]) ⟨h.positive.trans_le hu.1,hu.2⟩
    (by linarith only [hu.1,mul_le_mul_of_nonneg_right hm hρ.le])
    (show ‖x‖ + F.ρ ≤ 2*F.ρ by linarith only [hx])
  refine ⟨by constructor <;> norm_num,by norm_num,hc.positive,P.spin.positive,
    h,Rigid.Special.Source.Insertion.point_bounded hρ x,?_,fun u hu => (hl u hu).2.2,?_,?_⟩
  · exact Frame.point_support hρ (hl _ ⟨le_rfl,by linarith only [h.small]⟩).1
  · intro z
    rw [← Frame.point_shift]
    exact Frame.point_support hρ (region_covers h hx z)
  intro g hg z D hd
  rw [← Frame.point_shift]
  exact hc.window rfl hρ he h.large hn hg hx (z := z) (fun w hw => hd (region_covers h hx z w hw))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Gradient
end
