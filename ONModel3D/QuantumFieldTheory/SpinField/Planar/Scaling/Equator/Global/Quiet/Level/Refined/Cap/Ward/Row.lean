module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Component
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Real.Motion
import Mathlib.Tactic.FinCases

/-! The row at one aperture realizes every compact source separated
from the central slab. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward

open Critical MeasureTheory Filter Real Set Metric
open QFTInfra.Foundation (Point)
open QFTInfra.CFT (axis)
open Planar.Recovery.Plane.Footprint (planeLift)
open Selection.Letter.Packet.Field
open Selection.Letter.Packet.Field.Plane
open Uniqueness.Rank.Radial.Wall.Read (space)
open Equator.Rigid (normalizedKernel)
open Stress.Insertion.Radial (Eigen Lowest spatial)
open Scalar (Test)
open scoped Topology RealInnerProductSpace Matrix

variable {Q : FieldLaw 2} {Δ c : ℝ} {f : RealTest} {r : Spacing}
local notation "G" => Stress.magneticExtension (normalizedKernel Q)

namespace Component

variable (T : Component Q Δ)

theorem insertion_continuous (r : Spacing) : Continuous (T.insertion r) := by
  have hc : Continuous planeLift := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_const
    · exact Complex.continuous_re
    · exact Complex.continuous_im
  refine continuous_iff_seqContinuous.mpr fun x y hx => ?_
  exact (Selection.Return.Local.Response.insertion_tendsto T.system T.joint (R := r)
    T.vector ((hc.tendsto y).comp hx)).neg

theorem density_continuous (c : ℝ) (f : RealTest) (hf : HasCompactSupport ⇑f) :
    Continuous (T.density c f hf) :=
  (T.insertion_continuous _).inner continuous_const

variable (z : ℂ) (R : ℝ)

def row (r : Spacing) : Radial.Ambient Q :=
  ∫ y in ball z R, weight z R y • T.insertion r y

theorem row_integrable (r : Spacing) :
    IntegrableOn (fun y => weight z R y • T.insertion r y) (ball z R) :=
  (((weight_continuous z R).smul (T.insertion_continuous r)).continuousOn.integrableOn_compact
    (isCompact_closedBall z R)).mono_set ball_subset_closedBall

theorem response_eq (c : ℝ) (hf : HasCompactSupport ⇑f) (h : Clear r f) :
    T.response z R c f hf = ⟪T.row z R r,packet T.system c f hf⟫ := by
  rw [response,row,real_inner_comm,← integral_inner (T.row_integrable z R r)]
  refine integral_congr_ae (.of_forall fun y => ?_)
  dsimp only
  rw [real_inner_comm,real_inner_smul_left,T.density_eq c hf h y]

theorem diagonal_eq (a : Test Q c) (h : ∀ x ∈ tsupport ⇑a.f, r.val < x 0) :
    T.diagonal z R a =
      ⟪T.row z R r,packet T.system c (pair a.f) (pair_compact a.support)⟫ / ‖a.wave‖^2 := by
  rw [diagonal,T.response_eq z R c _ (show Clear r (pair a.f) from pair_support h)]

end Component

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward
end
