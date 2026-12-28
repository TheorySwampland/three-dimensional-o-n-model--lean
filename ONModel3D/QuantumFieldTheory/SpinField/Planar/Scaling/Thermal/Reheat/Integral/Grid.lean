module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Integral.Envelope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Position
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Active
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Envelope
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Cut

/-! Uniform pair control on the actual variable-temperature rows.
The physical points can lie in the same lattice cell. The estimate
at finitely many small lattice distances uses the lower endpoint of
the temperature band. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Integral

open Critical Filter MeasureTheory NonGaussian StatisticalMechanics.PhaseDiagram
open Critical.Drop (axial)
open QFTInfra.Foundation (Point)
open Length (Band)
open Length.Return (Active)
open scoped Topology

variable {n k L : ℕ} {η c C : ℝ}

theorem point (hn : 1 ≤ n) :
    ∃ A > (0:ℝ), ∀ β : Band, ∀ z : Site, ∃ k : ℕ, n ≤ k ∧ ‖z‖ + 1 ≤ 3 * (k:ℝ) ∧
      twoPoint (XY.freeState β) z ≤ A * axial (XY.freeState β) k := by
  let b : Band := ⟨betaChi/2,le_rfl,half_le_self NonGaussian.Threshold.betaChi_pos.le⟩
  have hb : 0 < axial (XY.freeState b) n := (Active.band b).axial_pos _
  let A := max 1 (axial (XY.freeState b) n)⁻¹
  have ha : 1 ≤ A := le_max_left _ _
  refine ⟨A,one_pos.trans_le ha,fun β z => ?_⟩
  let k := max n ⌊‖z‖⌋₊
  have hnk : n ≤ k := le_max_left _ _
  have hu : ‖z‖ < (k:ℝ)+1 :=
    (Nat.lt_floor_add_one _).trans_le (add_le_add_left (Nat.cast_le.mpr (le_max_right _ _)) _)
  refine ⟨k,hnk,by linarith only [hu,(Nat.one_le_cast.mpr (hn.trans hnk) : (1:ℝ) ≤ k)],?_⟩
  rcases le_total n ⌊‖z‖⌋₊ with h | h
  · have hk : (k:ℝ) ≤ ‖z‖ := by rw [show k = _ from max_eq_right h]; exact Nat.floor_le (norm_nonneg z)
    exact ((Active.band β).magnetic_order.le_axis hk).trans
      (le_mul_of_one_le_left ((Active.band β).axial_nonneg k) ha)
  have he : k = n := max_eq_left h
  have hp := (half_pos NonGaussian.Threshold.betaChi_pos).le
  have ht : axial (XY.freeState b) n ≤ axial (XY.freeState β) n :=
    StatisticalMechanics.PhaseDiagram.Threshold.free_twoPoint_mono hp β.property.1 _
  have h₁ : twoPoint (XY.freeState β) z ≤ 1 :=
    (le_abs_self _).trans (abs_spinTwoPoint_le_one _ _)
  rw [he]
  exact h₁.trans ((inv_mul_cancel₀ hb.ne').symm.le.trans
    (mul_le_mul (le_max_right _ _) ht hb.le (one_pos.trans_le ha).le))

theorem ratio {a d : ℝ} (hk : 1 ≤ k) (hl : 0 < L)
    (ha : a * L ≤ (1:ℝ)) (hd : 0 < d) (he : d ≤ a * (3*k)) :
    ((L:ℝ) / (min k L : ℕ))^2 ≤ 9 * (1+d^(-(2:ℝ))) := by
  have hL : 0 < (L:ℝ) := Nat.cast_pos.mpr hl
  have hK : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  rw [Real.rpow_neg hd.le,Real.rpow_two]
  rcases le_total k L with h | h
  · rw [min_eq_left h]
    have hx : (L:ℝ)/k ≤ 3/d := by
      rw [div_le_div_iff₀ hK hd]
      calc
        _ ≤ L * (a * (3*k)) := mul_le_mul_of_nonneg_left he hL.le
        _ = (a * L) * (3*k) := by ring
        _ ≤ _ := mul_le_of_le_one_left (by positivity) ha
    refine (pow_le_pow_left₀ (by positivity) hx 2).trans ?_
    rw [div_pow,div_eq_mul_inv]
    nlinarith
  rw [min_eq_right h,div_self hL.ne']
  nlinarith [show 0 ≤ (d^2)⁻¹ by positivity]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Integral
