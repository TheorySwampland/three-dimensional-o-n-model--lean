module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Stop.Boundary.Scale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! In the boundary layer the mirror difference pays one power of
the distance from the face. The source to sink distance is three times
the outer radius, including when the incoming step lands on the face. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Stop
open NonGaussian Threshold Bridge.Prediction Scaling.Endpoint
open StatisticalMechanics.Directional (adjacent mem_adjacent card_adjacent)
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)
open StatisticalMechanics.PhaseDiagram (abs_spinTwoPoint_le_one)
open Critical (pointDecayConstant pointDecayConstant_pos)

variable {ν : State} {R l : ℕ} {x y : Site}

/-- A step can approach the plane by at most one, including a landing
on the plane itself. The interior index starts at zero. -/
theorem layer_le_depth (e : Side) (hx : x ∈ box R) (hy : y ∈ adjacent x) :
    layer R e x ≤ depth R e y := by
  have h := mirror_adjacent e hx hy
  rw [mirror_coord, Int.natAbs_mul, show (2 : ℤ).natAbs = 2 from rfl] at h
  exact Nat.le_of_mul_le_mul_left h (by decide)

/-- Every possible stopping site remains a macroscopic distance from
the sink, including the neighbors just outside the cube. -/
theorem sink_leg (hν : IsFreeBoundaryState betaChi ν) (hR : 0 < R)
    (hx : x ∈ box R) (hy : y ∈ adjacent x) :
    twoPoint ν (sink R - y) ≤ Lower.axialFactor * prefixMaximum ν R / power R := by
  have hxy : y 0 ≤ x 0 + 1 := by
    obtain ⟨i, rfl|rfl⟩ := mem_adjacent.mp hy <;>
      simp only [Pi.add_apply, Pi.sub_apply, Pi.single_apply] <;> split <;> omega
  have hs : R ≤ ((sink R - y) 0).natAbs := by
    have h := (box_mem_iff x R).mp hx 0
    rw [Pi.sub_apply, sink, Pi.single_eq_same]
    omega
  exact (twoPoint_le_axial hν _ 0).trans
    ((axial_antitone hν hs).trans (Lower.axial_bound hν hR hR (by omega)))

private theorem boundary_mirror (hν : IsFreeBoundaryState betaChi ν) (hR : 0 < R)
    (e : Side) (hx : x ∈ box R) (hy : y ∈ adjacent x) (hk : layer R e x ≤ R) :
    twoPoint ν (mirror R e y - y) ≤
      Lower.axialFactor * prefixMaximum ν R / power (layer R e x + 1) := by
  by_cases h : layer R e x = 0
  · rw [h]
    simp only [power, zero_add, Nat.cast_one, Real.sqrt_one, mul_one, div_one]
    exact (le_abs_self _).trans ((abs_spinTwoPoint_le_one ν _).trans
      (one_le_mul_of_one_le_of_one_le Lower.axialFactor_ge_one (one_le_prefixMaximum hν hR)))
  have hd := (show layer R e x + 1 ≤ 2 * layer R e x by omega).trans (mirror_adjacent e hx hy)
  exact (twoPoint_le_axial hν _ e.1).trans
    ((axial_antitone hν hd).trans (Lower.axial_bound hν hR (by omega) (by omega)))

private def D : ℝ := 2 * (5 * 16 * pointDecayConstant * 32^3) + 640 * Lower.axialFactor

private theorem D_pos : 0 < D := by
  have := pointDecayConstant_pos
  have := Lower.axialFactor_pos
  unfold D
  positivity

private theorem boundary_gradient (hν : IsFreeBoundaryState betaChi ν) (hR : 16 ≤ R)
    (e : Side) (hx : x ∈ box R) (hk : 4 * (layer R e x + 1) ≤ R) :
    twoPoint ν x - twoPoint ν (mirror R e x) ≤
      D * (((layer R e x : ℝ) + 1) / R) * (prefixMaximum ν R / power R) := by
  have hr : 0 < R := by omega
  have hp : 0 < (R : ℝ) := Nat.cast_pos.mpr hr
  have hA := Lower.axialFactor_pos
  have hB := zero_lt_one.trans_le (one_le_prefixMaximum hν hr)
  have hC := pointDecayConstant_pos
  have hP := power_pos hr
  have hdist : 3 / 4 * (R : ℝ) ≤ ‖x‖ := by
    have hn := Nat.cast_le (α := ℝ) |>.mpr hk
    push_cast at hn
    linarith only [hn, layer_lower e hx]
  rcases le_total (80 * ((layer R e x : ℝ) + 1)) (R : ℝ) with hs|hs
  · have hw : ‖mirror R e x - x‖ ≤ (R : ℝ) / 40 := by
      rw [mirror_norm e hx]
      linarith only [hs]
    have hd := Cone.displacement hν hR hdist hw
    rw [add_sub_cancel, abs_sub_comm, mirror_norm e hx] at hd
    have hX : boxSum ν R / (R : ℝ)^3 ≤ prefixMaximum ν R / power R := by
      have hsq : power R * power R = (R : ℝ)^3 := by
        rw [← sq, power, mul_pow, Real.sq_sqrt hp.le]
        ring
      rw [← hsq, ← div_div]
      exact div_le_div_of_nonneg_right (by rw [power_eq hr]; exact le_prefixMaximum ν hr le_rfl)
        hP.le
    refine ((le_abs_self _).trans hd).trans (mul_le_mul ?_ hX
      (div_nonneg (boxSum_pos hν _).le (by positivity)) (mul_nonneg D_pos.le (by positivity)))
    rw [← mul_div_assoc, ← mul_div_assoc]
    have hw' : 2 * (5 * 16 * pointDecayConstant * 32^3) ≤ D :=
      le_add_of_nonneg_right (by positivity)
    exact div_le_div_of_nonneg_right
      ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right hw' (by positivity))) hp.le
  have hhalf : ((R / 2 : ℕ) : ℝ) < ‖x‖ := by
    have h := Nat.cast_le (α := ℝ) |>.mpr (show 2 * (R/2) ≤ R by omega)
    push_cast at h
    linarith only [h, hp, hdist]
  have hG : twoPoint ν x ≤ axial ν (R / 2) :=
    twoPoint_le_axial_of_notMem hν fun h => hhalf.not_ge (Critical.mem_box_norm.mp h)
  refine ((sub_le_self _ (twoPoint_nonneg hν _)).trans
    (hG.trans (axial_away hν hr (by omega) (by omega) (by omega)))).trans ?_
  rw [mul_div_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have hD : 640 * Lower.axialFactor ≤ D := le_add_of_nonneg_left (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hD (by positivity))
  rw [← mul_div_assoc, le_div_iff₀ hp]
  exact (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 8 * Lower.axialFactor)).trans_eq
    (by ring)

/-- One shallow arrival. After the gradient compensates the reflected
leg, the only remaining depth dependence is the inverse square root. -/
theorem boundary_edge (hν : IsFreeBoundaryState betaChi ν) :
    ∃ B : ℝ, 0 < B ∧ ∀ R : ℕ, 16 ≤ R → ∀ l : ℕ, 1 ≤ l → 8*l ≤ R → ∀ e : Side,
      ∀ x ∈ box R, ∀ y ∈ adjacent x, depth R e y ≤ l →
      (twoPoint ν x - twoPoint ν (mirror R e x)) * twoPoint ν (mirror R e y - y) *
        twoPoint ν (sink R - y) ≤
        B * prefixMaximum ν R ^ 3 / (R * power R ^ 2) * (√((layer R e x : ℝ) + 1))⁻¹ := by
  have hA := Lower.axialFactor_pos
  have hD := D_pos
  refine ⟨D * Lower.axialFactor ^ 2, by positivity, fun R hR l hl hlR e x hx y hy hd => ?_⟩
  have hr : 0 < R := by omega
  have hp : 0 < (R : ℝ) := Nat.cast_pos.mpr hr
  have hH := zero_lt_one.trans_le (one_le_prefixMaximum hν hr)
  have hP := power_pos hr
  have hk := (layer_le_depth e hx hy).trans hd
  have hb := power_pos (Nat.succ_pos (layer R e x))
  have h := mul_le_mul (boundary_gradient hν hR e hx (by omega))
    (boundary_mirror hν hr e hx hy (by omega)) (twoPoint_nonneg hν _) (by positivity)
  refine (mul_le_mul h (sink_leg hν hr hx hy) (twoPoint_nonneg hν _) (by positivity)).trans_eq ?_
  simp only [power, Nat.cast_add, Nat.cast_one]
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Stop
end
