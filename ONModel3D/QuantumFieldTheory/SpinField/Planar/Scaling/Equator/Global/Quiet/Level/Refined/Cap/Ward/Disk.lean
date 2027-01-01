module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Point
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FunProp

/-! A disk response and the diagonal charge use the same Ward-normalized
entry. Pairing against a common aperture also gives a single real
Hilbert-space vector for any fixed time margin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward

open Critical MeasureTheory Filter Real Set Metric
open Selection.Letter.Packet.Field
open Scalar (Test)
open scoped Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ c : ℝ} {f : RealTest} {r : Spacing}

def weight (z : ℂ) (R : ℝ) (y : ℂ) := π * (R^2 - ‖y-z‖^2) / R

theorem weight_continuous (z : ℂ) (R : ℝ) : Continuous (weight z R) := by
  unfold weight
  fun_prop

namespace Tensor

variable (T : Tensor Q Δ) (z : ℂ) (R : ℝ)

def response (c : ℝ) (f : RealTest) (hf : HasCompactSupport ⇑f) :=
  ∫ y in ball z R, weight z R y * T.density c f hf y

def diagonal (a : Test Q c) :=
  T.response z R c (pair a.f) (pair_compact a.support) / ‖a.wave‖^2

def row (r : Spacing) : Radial.Ambient Q :=
  ∫ y in ball z R, weight z R y • T.insertion r y

theorem row_integrable (r : Spacing) :
    IntegrableOn (fun y => weight z R y • T.insertion r y) (ball z R) :=
  (((weight_continuous z R).smul (T.insertion_continuous r)).continuousOn.integrableOn_compact
    (isCompact_closedBall z R)).mono_set ball_subset_closedBall

theorem response_integrable (c : ℝ) (f : RealTest) (hf : HasCompactSupport ⇑f) :
    IntegrableOn (fun y => weight z R y * T.density c f hf y) (ball z R) :=
  (((weight_continuous z R).mul (T.density_continuous c f hf)).continuousOn.integrableOn_compact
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

end Tensor

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward
end
