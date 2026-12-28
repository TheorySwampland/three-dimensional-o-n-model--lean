module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Shell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Coulomb.Stationary
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Coulomb.Decay
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! Separation of two identical real dipoles on the time axis. The
lower Ginibre pairing and the three upper Wick pairings are read
on the same critical mesh. Only the crossed terms decay. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Pair

open Critical Critical.Interaction Collision Filter NonGaussian QFTInfra.Foundation
open Harmonic.Pair (axisPoint)
open Thermal.Crossing.Coulomb (Bounds cost four stationary_readings)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {r t : ℝ}

def points (r t : ℝ) : Config 2 4 := fun i => axisPoint (![0, r, t, t+r] i)

theorem distinct (hr : 0 < r) (ht : r < t) : Function.Injective (points r t) := by
  have h : StrictMono (![0, r, t, t+r] : Fin 4 → ℝ) := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i
    · exact hr
    · exact ht
    · exact lt_add_of_pos_right t hr
  intro i j he
  exact h.injective (by simpa only [points, axisPoint, Pi.single_eq_same] using congrFun he 0)

theorem scale (r t : ℝ) : r • points 1 t = points r (r * t) := by
  have hx (u : ℝ) : r • axisPoint u = axisPoint (r*u) := by
    funext j
    by_cases hj : j = 0 <;> simp [axisPoint, hj]
  funext i
  simp only [Pi.smul_apply, points, hx]
  fin_cases i <;> simp [mul_add]

variable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)

include hν hS hp hQ

private theorem axial_pair {x y : ℝ} (h : x < y) :
    Thermal.Crossing.Coulomb.pair (Magnetic.kernel Q) (axisPoint x) (axisPoint y) =
      line Q (y-x) := by
  have hne : axisPoint x ≠ axisPoint y := fun he =>
    h.ne (by simpa only [axisPoint, Pi.single_eq_same] using congrFun he 0)
  rw [Thermal.Crossing.Coulomb.pair, radial hν hS hp hQ hne]
  have he : axisPoint x - axisPoint y = axisPoint (x-y) := by
    funext i
    by_cases hi : i = 0 <;> simp [axisPoint, hi]
  rw [he]
  simp [radius, axisPoint, Pi.single_apply, Real.sqrt_sq_eq_abs, abs_of_neg (sub_neg.mpr h)]

theorem bounds (hr : 0 < r) (ht : r < t) :
    Bounds (four (Magnetic.kernel Q) (points r t)) (line Q r ^ 2) (line Q t ^ 2)
      (line Q (t+r) * line Q (t-r)) := by
  have h := (stationary_readings hν hS hp hQ).bounds (distinct hr ht)
  have ht' := hr.trans ht
  have h₁ := lt_add_of_pos_right t hr
  have h₂ := lt_add_of_pos_left r ht'
  have ha : points r t 0 = axisPoint 0 := rfl
  have hb : points r t 1 = axisPoint r := rfl
  have hc : points r t 2 = axisPoint t := rfl
  have hd : points r t 3 = axisPoint (t+r) := rfl
  simpa only [cost, ha, hb, hc, hd,
    axial_pair hν hS hp hQ hr, axial_pair hν hS hp hQ ht, axial_pair hν hS hp hQ ht',
    axial_pair hν hS hp hQ h₁, axial_pair hν hS hp hQ h₂,
    axial_pair hν hS hp hQ (ht'.trans h₁), sub_zero, add_sub_cancel_right,
    add_sub_cancel_left, sq] using h

/-- A window estimate for the cluster suffices for decay. No
growth margin or scaling exponent is needed. -/
theorem decay : Tendsto (line Q) atTop (𝓝 0) := by
  obtain ⟨C, _, hw⟩ := Thermal.Crossing.Coulomb.stationary_window hν hS hp hQ
  obtain ⟨_, _, hm, hk, _⟩ := Magnetic.reconstructs hν hS hp hQ
  have hd : Tendsto (fun t : ℝ => (t / 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_id.atTop_div_const two_pos)
  have hu := ((hd.pow 3).add hd).const_mul C
  rw [zero_pow (by decide : 3 ≠ 0), add_zero, mul_zero] at hu
  refine squeeze_zero' ((eventually_gt_atTop 0).mono fun _ hr =>
    (line_order hν hS hp hQ hr le_rfl).1) ?_ hu
  exact (eventually_gt_atTop 0).mono fun _ hr =>
    Thermal.Crossing.Coulomb.axis_bound hw hm.1 hk hr

theorem factor (hr : 0 < r) :
    Tendsto (fun t => four (Magnetic.kernel Q) (points r t)) atTop (𝓝 (line Q r ^ 2)) := by
  have h := decay hν hS hp hQ
  have h₁ : Tendsto (fun t => line Q (t+r)) atTop (𝓝 0) :=
    h.comp (tendsto_atTop_add_const_right atTop r tendsto_id)
  have h₂ : Tendsto (fun t => line Q (t-r)) atTop (𝓝 0) :=
    by simpa only [Function.comp_def, sub_eq_add_neg, id_eq] using
      h.comp (tendsto_atTop_add_const_right atTop (-r) tendsto_id)
  have hu := ((tendsto_const_nhds (x := line Q r ^ 2)).add (h.pow 2)).add (h₁.mul h₂)
  rw [zero_pow two_ne_zero, zero_mul, add_zero, add_zero] at hu
  have hb := (eventually_gt_atTop r).mono fun _ ht => bounds hν hS hp hQ hr ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (hb.mono fun _ h => h.first) (hb.mono fun _ h => h.upper)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Pair
end
