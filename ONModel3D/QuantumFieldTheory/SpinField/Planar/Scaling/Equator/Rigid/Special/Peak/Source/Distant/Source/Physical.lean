module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Distant.Source.Calibration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A single physical field profile contains all estimates independent
of the outer site. The two calibration bounds are only specialized
after that site is selected. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Field

open Real Set Metric Critical NonGaussian Stress.Fixed MeasureTheory
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame cut PositiveSource)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Source.Lattice (Window)
open QFTInfra.Foundation (Point)

variable {ν : Construction.Mesh.Grid.Law} {F : Frame} {w : Window}
    {A B L ρ K M a δ ε t : ℝ} {x y c : Point 2} {f g ω : Point 2 → ℝ}
    {G : Primitive.Control}

variable {H M' d m r b k σ : ℝ} {z : Site}

variable {S : Shell F.ν A G} {q p D l U X α e : ℝ} {ω' : Point 2 → ℝ}
open Scale (signal)

structure Physical (F : Frame) {A : ℝ} {G : Primitive.Control} (S : Shell F.ν A G)
    (w : Window) (M a q p D l b U δ K ρ L m : ℝ) (c x : Point 2)
    (ω g ω' : Point 2 → ℝ) (t : ℝ) : Prop where
  frame : Fee.Stage F S w M a q p D l b U δ
  supply : Optics.Constants F.ν K
  high : Chart.plain K+1 ≤ A
  epoch : p ≤ δ/16
  deep : 100 ≤ M
  small : m ≤ M/100
  far : w.L ≤ exp (M/100)
  shape : Shape 1 ρ L c ω
  range : Range 1 ρ L c x m
  perturb : Wide L c x g
  nonneg : 0 ≤ g
  unit : t ∈ Icc (0:ℝ) 1
  height : ∀ y, |ω' y - ω y| ≤ 1

def total (F : Frame) (w : Window) (ω g : Point 2 → ℝ) (t : ℝ) :=
  F.source (cut w.f) ω + t • g

structure Mark (F : Frame) (w : Window) (z : Site) (c : Point 2) (k D K L δ : ℝ) : Prop where
  large : 10^10 ≤ k
  high : exp 5 ≤ k
  distance : ‖F.position z‖ = k
  upper : k ≤ 4*w.L
  shift : 4*depth c ≤ k^δ
  field : expense K L ≤ k^δ
  budget : D ≤ k^(δ/2)

namespace Physical

variable (v : Physical F S w M a q p D l b U δ K ρ L m c x ω g ω' t)
    (h : Mark F w z c k D K L δ)
include v h

theorem zone : Fee.Zone F S w M a q p D l b U δ (total F w ω g t) ω'
    z k (price K+1) (signal δ (weak δ ρ) k) := by
  have hr := v.frame.margin
  have hk : 1 ≤ k := by linarith only [h.large]
  have hc : depth c ≤ k := by
    have hu := (rpow_le_rpow_of_exponent_le hk hr.2).trans_eq (rpow_one _)
    linarith only [hu,h.shift,depth_one c]
  have hσ : S.σ ≤ 1/8 := by linarith only [S.reserve,S.small.2]
  have he (j : Site) := bound (z := j) v.shape v.range v.height v.frame v.epoch v.deep v.small v.far
    h.high hc h.upper h.budget
  refine ⟨v.frame,positive v.supply v.shape v.range v.frame.test v.high v.perturb v.nonneg v.unit,
    add_nonneg (price_pos v.supply.price.1).le zero_le_one,
    regular v.supply v.shape v.range v.frame.test v.perturb v.nonneg v.unit v.frame.opening.small hσ,
    one_le_mul_of_one_le_of_one_le (weak_one v.range.unit hr.1) (one_le_rpow hk hr.1.le),
    ?_,?_,h.large,h.distance,h.upper⟩
  · exact he 0 (by rw [Frame.position_zero,norm_zero]; linarith only [hk])
  exact he z h.distance.le

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Field
end
