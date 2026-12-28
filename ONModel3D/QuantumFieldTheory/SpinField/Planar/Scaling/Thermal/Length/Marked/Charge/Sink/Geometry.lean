module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio.History
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Patch.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.ResidencePower.Geometry
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Outward.Window
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Drop.Result
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Uniform comparisons on two separated boxes. The charge-one
drop uses only the ordinary power gain, even at the unit radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Transfer.Sink

open Filter NonGaussian StatisticalMechanics.PhaseDiagram
open Collision.Fusion (A)
open Return (Active)

open Collision (State)
open Pressure (box_mem_iff)
open ResidencePower
open Qualification (amplitude)

variable {ν : State} {ρ C : ℝ} {x y b : Site} {r R i D : ℕ}

/-- The unit radius is paid directly on the closed temperature band. -/
theorem multiple (hρ : 0 ≤ ρ) (L : ℕ) :
    ∃ c > (0:ℝ), ∀ (β : Band) (i : ℕ),
      Charge.Regular (amplitude (XY.freeState β)) (-ρ) ((2:ℝ)^ρ) (2^i) →
        c * amplitude (XY.freeState β) (2^i) ≤ amplitude (XY.freeState β) (L*2^i) := by
  obtain ⟨c, hc, hl⟩ := Return.Patch.amplitude_multiple ρ
    (Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 2) hρ) L
  let e := Critical.Drop.axial (XY.freeState (NonGaussian.betaChi/2)) L ^ 2
  have he : 0 < e := sq_pos_of_pos (free_axial_pos (half_pos NonGaussian.Threshold.betaChi_pos) L)
  refine ⟨min c e, lt_min hc he, ?_⟩
  intro β i hr
  have hν := Active.band β
  rcases i with _ | i
  · rw [pow_zero, mul_one]
    exact (mul_le_of_le_one_right (lt_min hc he).le
      (Ratio.amplitude_le_one (in_band β.property).1.le 1)).trans
        ((min_le_right _ _).trans (Ratio.floor β.property le_rfl))
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _)
      (hν.amplitude_pos _).le).trans (hl hν _ (by omega) hr)

theorem kernel (hρ : 0 ≤ ρ) (D : ℕ) :
    ∃ κ > (0:ℝ), ∀ (β : Band) (i : ℕ),
      Charge.Regular (amplitude (XY.freeState β)) (-ρ) ((2:ℝ)^ρ) (2^i) →
      ∀ x ∈ near (2^i), ∀ y ∈ far D (2^i),
        κ * amplitude (XY.freeState β) (2^i)^2 ≤ Charge.kernel (XY.freeState β) (y-x) := by
  obtain ⟨c, hc, hl⟩ := multiple hρ (6*extent D)
  refine ⟨c^2, sq_pos_of_pos hc, ?_⟩
  intro β i hr x hx y hy
  have hν := Active.band β
  rw [← mul_pow]
  refine (pow_le_pow_left₀ (mul_nonneg hc.le (hν.amplitude_pos _).le) (hl β i hr) 2).trans ?_
  rw [amplitude, Charge.axial, Real.sq_sqrt (hν.kernel_pos _).le]
  exact hν.kernel_order.axis_le (cross hx hy).2

/-- Pick the separation before the temperature and inner radius. -/
theorem drop (hC : 0 < C) :
    ∃ D : ℕ, ∀ {ν : State}, Active ν → ∀ r : ℕ, 0 < r →
      ∀ x ∈ near r, ∀ y ∈ far D r, C * twoPoint ν (y-x) ≤ twoPoint ν x := by
  obtain ⟨m, hm⟩ := exists_nat_gt (C * 4000000)
  have hp : 0 < (m:ℝ) := lt_trans (by positivity) hm
  refine ⟨256*m^7, ?_⟩
  intro ν hν r hr x hx y hy
  have ha := (hν.magnetic_order.le_axis_coord (y-x) 0).trans
    (hν.magnetic_order.antitone ((Nat.le_add_right _ _).trans (cross hx hy).1))
  refine (mul_le_mul_of_nonneg_left ha hC.le).trans (le_trans ?_
    (hν.magnetic_order.axis_le (near_l1 hx)))
  rw [show 256*m^7*(5*r) = 256*(5*r)*m^7 by ring]
  refine (mul_le_mul_of_nonneg_left (Critical.Drop.axial_power_gain hν.regular
    (by positivity : 0 < 5*r) (Nat.cast_pos.mp hp)) hC.le).trans ?_
  rw [← mul_assoc, ← mul_div_assoc]
  exact mul_le_of_le_one_left (hν.axial_nonneg _) ((div_le_one hp).mpr hm.le)

theorem remote (hb : b ∈ Encounter.cube (fun _ => 10*(R:ℤ)) R) :
    b ∈ box (20*R) ∧ (R:ℝ) ≤ ‖b‖ := by
  constructor
  · refine (box_mem_iff _ _).mpr ?_
    intro i
    have h := Encounter.mem_cube.mp hb i
    omega
  · have h := Encounter.mem_cube.mp hb 0
    exact Long.Outward.norm_of_coord (by omega)

theorem shift (hg : 2 * extent D * r ≤ R)
    (hb : b ∈ Encounter.cube (fun _ => 10*(R:ℤ)) R) (hx : x ∈ shell D r) :
    x-b ∈ box (20*R) ∧ (R:ℝ) ≤ ‖x-b‖ := by
  rw [mul_assoc] at hg
  have hx' := (box_mem_iff _ _).mp (shell_subset D r hx)
  constructor
  · refine (box_mem_iff _ _).mpr ?_
    intro i
    have h := Encounter.mem_cube.mp hb i
    specialize hx' i
    rw [Pi.sub_apply]
    omega
  · have h := Encounter.mem_cube.mp hb 0
    specialize hx' 0
    exact Long.Outward.norm_of_coord (by rw [Pi.sub_apply]; omega)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Transfer.Sink
end
