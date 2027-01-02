module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard.Area
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Packing.Series
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The physical probability measure obeys the cubic ball bound for chordal
distance. Apply the factorial packing estimate to all ordered tuples. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard

open MeasureTheory Set Metric
open QFTInfra.Foundation (Point)
open Network.Volume (unitVolume unitVolume_pos)
open Atlas (area north north_norm embed embed_norm embed_continuous origin jac)
open scoped ENNReal Topology Classical

variable {n m : ℕ} {r t : ℝ}

open Letter.Period.Magnetic
open QFTInfra.Foundation (Config)
open Finset (prod_nonneg)

def chord (x y : Point 2) := dist (embed x) (embed y)

def areaCost := (surface.real univ)⁻¹ * (8 * unitVolume)
def packingCost := max (areaCost * 2^3) 8

theorem areaCost_pos : 0 < areaCost :=
  mul_pos (inv_pos.mpr mass_pos) (mul_pos (by norm_num) unitVolume_pos)

theorem packingCost_nonneg : 0 ≤ packingCost :=
  (by norm_num : (0:ℝ) ≤ 8).trans (le_max_right ..)

theorem ball_bound (z : Atlas.Space) (hz : ‖z‖ = 1) (hr : 0 < r) (hs : r ≤ 1) :
    law (embed ⁻¹' ball z r) ≤ ENNReal.ofReal (areaCost * r^3) := by
  rw [law_apply (embed_continuous.measurable measurableSet_ball),
    surface_apply measurableSet_ball,← ofReal_measureReal (measure_ne_top area (ball z r)),
    ← ENNReal.ofReal_mul (inv_nonneg.mpr mass_pos.le),areaCost,mul_assoc]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (Atlas.ball_area hz hr hs) (inv_nonneg.mpr mass_pos.le))

theorem cubic : Packing.Cubic law chord packingCost := by
  intro y t ht
  by_cases hs : 2*t ≤ 1
  · have hh : {x | 0 < chord x y ∧ chord x y ≤ t} ⊆ embed ⁻¹' ball (embed y) (2*t) :=
      fun _ hx => hx.2.trans_lt (lt_two_mul_self ht)
    refine (measure_mono hh).trans ((ball_bound _ (embed_norm y) (by positivity) hs).trans ?_)
    rw [mul_pow,← mul_assoc]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
  refine (prob_le_one).trans (ENNReal.one_le_ofReal.mpr ?_)
  have hu := one_le_pow₀ (le_of_not_ge hs) (n := 3)
  rw [mul_pow,show (2:ℝ)^3 = 8 by norm_num] at hu
  exact hu.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))

def nearest (x : Config 2 n) (i : Fin n) :=
  Packing.nearest (fun a b => chord (x a) (x b)) Finset.univ i

theorem nearest_nonneg (x : Config 2 n) (i : Fin n) : 0 ≤ nearest x i :=
  Packing.nearest_nonneg _ _ _ (fun _ _ => dist_nonneg)

theorem nearest_upper (x : Config 2 n) (i : Fin n) : nearest x i ≤ 1 :=
  Packing.nearest_le_one ..

theorem nearest_le (x : Config 2 n) {i j : Fin n} (h : j ≠ i) :
    nearest x i ≤ chord (x i) (x j) :=
  Packing.nearest_le _ _ _ (Finset.mem_univ j) h

theorem linked : Packing.Linked chord (nearest (n := n)) := by
  intro x i
  refine ⟨nearest_nonneg _ _,?_⟩
  rcases Packing.nearest_link (fun a b => chord (x a) (x b)) Finset.univ i with
    he|⟨j,_,hj,he⟩
  · exact .inl he.ge
  exact .inr ⟨j,hj,he⟩

theorem chord_measurable : Measurable (Function.uncurry chord) :=
  (embed_continuous.measurable.comp measurable_fst).dist
    (embed_continuous.measurable.comp measurable_snd)

def majorant (α : ℝ) (x : Config 2 n) := ∏ i, nearest x i ^ (-α)

theorem packing {α : ℝ} (hα : 0 ≤ α) (hu : 2*α < 3) (n : ℕ) :
    (∫⁻ x : Config 2 n, ENNReal.ofReal (majorant α x) ∂Measure.pi (fun _ => law)) ≤
      ENNReal.ofReal (Packing.rate packingCost α ^ n * (n.factorial:ℝ)^(α/3)) := by
  simpa only [majorant,Fintype.card_fin] using cubic.factorial chord_measurable
    packingCost_nonneg hα hu (linked (n := n))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard
end
