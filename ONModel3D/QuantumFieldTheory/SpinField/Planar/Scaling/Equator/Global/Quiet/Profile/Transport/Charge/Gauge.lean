module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Gradient.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Charge.Translation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Choose all aperture constants before the frame and the two
puncture radii are fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport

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
open Selection.Observation.Estimate.Discrete (Raw vector tensor diff)
open Rigid.Special.Source.Flux (speed)
open Rigid.Special.Source.Insertion (point_bounded)

variable {P : Pricing F.ν B} {d r v L H b : ℝ} {U : Raw} {X : Observable}
    {c : Costs F.ν} {j : Fin 3}

open Transport.Gradient (Value Walls Pressure radius size fee)

structure Gauge (ν : State) (B : ℝ) where
  price : Pricing ν B
  M : ℝ
  L : ℝ
  C : ℝ
  n : ℕ
  rates : Fin 3 → ℝ
  depth : Fin 3 → ℕ
  walls : Walls ν M L
  sensor : Value ν B C n
  slope : ∀ i, Pressure ν B i (rates i) (depth i)

theorem gauge (hν : IsFreeBoundaryState betaChi ν) (hB : 0 ≤ B) :
    Nonempty (Gauge ν B) := by
  obtain ⟨p⟩ := Insertion.pricing hν hB
  obtain ⟨m,l,hw⟩ := Gradient.walls hν
  obtain ⟨a,n,hv⟩ := Gradient.value hν hB
  choose K N h using Gradient.pressure hν hB
  exact ⟨⟨p,m,l,a,n,K,N,hw,hv,h⟩⟩

namespace Gauge

variable (g : Gauge ν B)

def factor := max (2*g.price.U) g.M

def depthBound := max (max g.price.size g.n) (∑ i, g.depth i)

def amount (p C K : ℝ) := fee g.price.A g.price.C p g.factor C K + g.price.A * K

def cost := g.amount (3/4) g.C g.price.K +
  ∑ i, g.amount (7/4) (g.rates i) (g.L*size i)

theorem factor_pos : 0 < g.factor :=
  lt_of_lt_of_le (by linarith only [g.walls.large] : 0 < g.M) (le_max_right ..)

theorem amount_pos (hp : v < 9/4) (hc : 0 < C) (hk : 0 < K) : 0 < g.amount v C K := by
  have hu := g.factor_pos
  have ha := g.price.wall.pos
  have hb := g.price.field.positive
  have he := transferCost_pos ha hb hp
  unfold amount fee Gradient.opening expense
  positivity

theorem positive : 0 < g.cost :=
  add_pos (g.amount_pos (by norm_num) g.sensor.positive g.price.spin.positive)
    (Finset.sum_pos (fun i _ => g.amount_pos (by norm_num) (g.slope i).positive
      (mul_pos g.walls.positive (Gradient.size_pos i))) Finset.univ_nonempty)

theorem value_le : g.amount (3/4) g.C g.price.K ≤ g.cost :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun i _ =>
    (g.amount_pos (by norm_num) (g.slope i).positive
      (mul_pos g.walls.positive (Gradient.size_pos i))).le)

theorem slope_le (i : Fin 3) : g.amount (7/4) (g.rates i) (g.L*size i) ≤ g.cost :=
  (Finset.single_le_sum (f := fun j => g.amount (7/4) (g.rates j) (g.L*size j))
    (fun j _ => (g.amount_pos (by norm_num) (g.slope j).positive
      (mul_pos g.walls.positive (Gradient.size_pos j))).le) (Finset.mem_univ i)).trans
    (le_add_of_nonneg_left
      (g.amount_pos (by norm_num) g.sensor.positive g.price.spin.positive).le)

end Gauge

structure Fine (F : Frame) {B : ℝ} (g : Gauge F.ν B) (r : ℝ) : Prop where
  time : 0 ≤ F.t
  smooth : 0 < F.ρ
  large : (g.depthBound:ℝ) ≤ F.ρ*exp F.t
  space : g.factor*F.ρ ≤ r
  small : 8*r ≤ 1

variable {g : Gauge F.ν B}

theorem Fine.ready (h : Fine F g r) : F.Ready g.price (g.factor*F.ρ) := by
  have hs : g.price.size ≤ g.depthBound := (le_max_left ..).trans (le_max_left ..)
  have hu : 2*g.price.U ≤ g.factor := le_max_left ..
  exact ⟨h.time,h.smooth,(Nat.cast_le.mpr hs).trans h.large,
    mul_le_mul_of_nonneg_right (by linarith only [hu,g.price.spin.size]) h.smooth.le,
    by linarith only [h.space,h.small]⟩

theorem Fine.bound (h : Fine F g r) : g.depthBound ≤ radius F := by
  apply (Nat.cast_le (α := ℝ)).mp
  refine le_trans ?_ (Nat.le_ceil _)
  linarith only [h.large,h.ready.large]

theorem Fine.sensor (h : Fine F g r) (hx : ‖x‖ ≤ F.ρ) :
    Gradient.Input F g.price (F.point x) 3 (3/4) g.factor g.C g.price.K :=
  Gradient.point_input h.ready g.sensor (le_max_left ..)
    ((show g.n ≤ g.depthBound from (le_max_right ..).trans (le_max_left ..)).trans h.bound) hx

theorem Fine.slope (h : Fine F g r) (hx : ‖x‖ ≤ F.ρ) (i : Fin 3) :
    Gradient.Input F g.price (derivative F x i) 4 (7/4) g.factor (g.rates i) (g.L*size i) :=
  Gradient.derivative_input h.ready (g.slope i) g.walls (le_max_right ..)
    ((Finset.single_le_sum (f := g.depth) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
      ((le_max_right ..).trans h.bound)) hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport
end
