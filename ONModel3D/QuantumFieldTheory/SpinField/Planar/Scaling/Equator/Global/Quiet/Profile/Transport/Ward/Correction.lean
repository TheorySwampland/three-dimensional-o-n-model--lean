module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Ward.Drift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Ward.Offset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Move the scalar factors of the counterterm to the nearest lattice
site. The sensor itself moves at the separate bare-spin price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward

open Critical NonGaussian Filter MeasureTheory StatisticalMechanics Real Set
open Stress.Fixed
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Insertion (Frame PositiveSource CompactSource cut cut_mem cut_one cut_zero)
open Rigid.Special.Source.Insertion (bulk cov)
open scoped Topology

variable {F : Frame} {a : Velocity} {x y o : Point 2} {i : Fin 3}
    {f ω : Point 2 → ℝ} {B L D u v r M K H : ℝ}

open Equator.Quiet.Profile.Price (Paid)
open QFTInfra.LatticeMaximalCorrelation (shift_sub)
open Selection.Observation.Estimate.Discrete (Raw)
open Equator.Window.Ramp.Budget.Plan.Scale (State)
open Rigid.Special.Source.Insertion (point_bounded)

variable {ν : State} {g : Gauge F.ν B} {c : Costs F.ν}
    {U : Raw} {z : Site} {d b e A : ℝ} {X Y : Observable}

def contactFactor (F : Frame) (a : Velocity) (u : ℝ) (f ω : Point 2 → ℝ) (x : Point 2) :=
  a.weight x * (f x * counter F u ω x)

def contactBound (B D H L A : ℝ) :=
  A*(B*(L+(3+H))) + A*(D*(L+(3+H))) + A*(B*(H*D))

theorem scalar_product {a' b' c' a b c : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B)
    (hb' : |b'| ≤ B) (hc' : |c'| ≤ L+(3+H))
    (hd : |a'-a| ≤ A*r) (he : |b'-b| ≤ D*r) (hf : |c'-c| ≤ H*D*r) :
    |a'*(b'*c') - a*(b*c)| ≤ contactBound B D H L A * r := by
  have h₁ := (abs_nonneg _).trans ha
  have h₂ := (abs_nonneg _).trans hb
  have h₄ := (abs_nonneg _).trans hd
  have h₅ := (abs_nonneg _).trans he
  rw [show a'*(b'*c')-a*(b*c) = (a'-a)*(b'*c') + a*((b'-b)*c') + a*(b*(c'-c)) by ring]
  refine (abs_add_le ..).trans ((add_le_add (abs_add_le ..) le_rfl).trans ?_)
  simp only [abs_mul]
  refine (add_le_add (add_le_add
    (mul_le_mul hd (mul_le_mul hb' hc' (abs_nonneg _) h₂) (by positivity) h₄)
    (mul_le_mul ha (mul_le_mul he hc' (abs_nonneg _) h₅) (by positivity) h₁))
    (mul_le_mul ha (mul_le_mul hb hf (abs_nonneg _) h₂) (by positivity) h₁)).trans_eq ?_
  unfold contactBound
  ring

theorem contact_factor (h : Slope F.ν H) (hc : |F.count u| ≤ L) (hf : Regular B D M f ω)
    (hd : 0 ≤ D) (ha : MotionBound a x y F.ρ A) (hx : ‖x‖ ≤ F.ρ) :
    |contactFactor F a u f ω y| ≤ contactBound B D H L A ∧
    |contactFactor F a u f ω (x+y) - contactFactor F a u f ω y| ≤
      contactBound B D H L A * F.ρ := by
  have hb (q) : |f q| ≤ B := by rw [abs_of_nonneg (hf.range _).1]; exact (hf.range _).2
  have hr : dist (x+y) y ≤ F.ρ := by rw [dist_eq_norm,add_sub_cancel_right]; exact hx
  have hp := (abs_nonneg _).trans ha.weight
  have hB := (abs_nonneg _).trans (hb y)
  have hL := (abs_nonneg _).trans hc
  have hH := h.positive
  constructor
  · rw [contactFactor,abs_mul,abs_mul]
    refine (mul_le_mul ha.weight (mul_le_mul (hb y) (counter_le h hc ω y)
      (abs_nonneg _) hB) (by positivity) hp).trans ?_
    unfold contactBound
    exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  exact scalar_product ha.weight (hb y) (hb _) (counter_le h hc ω _) ha.weight_change
    ((hf.slope _ _).trans (mul_le_mul_of_nonneg_left hr hd))
    ((counter_move h hf u _ _).trans (mul_le_mul_of_nonneg_left hr (mul_nonneg hH.le hd)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward
end
