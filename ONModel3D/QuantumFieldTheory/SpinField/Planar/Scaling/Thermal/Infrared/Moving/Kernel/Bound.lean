module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Integral.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Assembly.Grid
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Envelope
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Profile
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Length

/-! The strict axial power bounds pairs on the entire thermal row.
The comparison radius is cut off at one physical unit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Kernel

open Critical Filter NonGaussian QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open StatisticalMechanics.PhaseDiagram
open Critical.Drop (axial)
open Stress.Geometry (radius_pos)
open Stress.Shear.Net.Quadrature (tile)
open Length.Return (Active)
open Uniqueness.Rank.Radial.Angular.Lattice (gap gap_one)
open scoped Topology

variable {S : LatticeFamily} {b : ℕ → Length.Band} {a z : ℕ → Spacing}
    {Y : FieldLaw 2} {η c C : ℝ}

private theorem ratio {a d α : ℝ} {k L : ℕ} (hk : 0 < k) (hL : 0 < L)
    (hα : 0 < α) (ha : a * L ≤ 1) (hd : 0 < d) (he : d ≤ a * (6*k)) :
    ((L : ℝ) / (min k L : ℕ)) ^ α ≤ (6 : ℝ) ^ α * (1 + d ^ (-α)) := by
  have hl : 0 < (L : ℝ) := Nat.cast_pos.mpr hL
  have hp : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  rcases le_total k L with h | h
  · rw [min_eq_left h]
    have hx : (L : ℝ) / k ≤ 6 / d := by
      rw [div_le_div_iff₀ hp hd]
      calc
        _ ≤ L * (a * (6*k)) := mul_le_mul_of_nonneg_left he hl.le
        _ = (a * L) * (6*k) := by ring
        _ ≤ _ := mul_le_of_le_one_left (by positivity) ha
    refine (Real.rpow_le_rpow (by positivity) hx hα.le).trans ?_
    rw [Real.div_rpow (by norm_num) hd.le, Real.rpow_neg hd.le, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)
  rw [min_eq_right h, div_self hl.ne', Real.one_rpow]
  exact one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by norm_num) hα.le)
    (le_add_of_nonneg_right (Real.rpow_nonneg hd.le _))

theorem scaled (h : Reheat.Realization S b a z Y) (hg : Reheat.Growth η c C)
    (hη : 0 < η) (hc : 0 < c) (hC : 0 < C) :
    ∃ α B : ℝ, 0 < α ∧ α < 3/2 ∧ 0 < B ∧
      ∀ᶠ i in atTop, ∀ x y : Point 2, x ≠ y →
        (Real.sqrt 2 * (z i).val)^2 *
          twoPoint (XY.freeState (b i)) (tile (a i) y - tile (a i) x) ≤ B * gap α x y := by
  obtain ⟨n,_,D,hn,_,hD,hh⟩ := hg.axial_bounds hη hc hC
  obtain ⟨A,hA,hpoint⟩ := Reheat.Integral.point hn
  let α := max 1 (3/2-η)
  have hα : 0 < α := zero_lt_one.trans_le (le_max_left ..)
  have hα' : α < 3/2 := max_lt (by norm_num) (by linarith)
  refine ⟨α, A * D * (6:ℝ)^α * 4, hα, hα', by positivity, ?_⟩
  filter_upwards [h.unit.eventually_le_const one_lt_two, h.mass.eventually_le_const zero_lt_one,
    (Reheat.distance_top h.fine one_pos).eventually_ge_atTop n,
    h.fine.eventually_le_const zero_lt_one] with i hi hm hL hf x y hxy
  let L := Reheat.distance (a i) 1
  have hv := Active.band (b i)
  have hl : (L : ℝ) ≤ (a i).val⁻¹ := by
    unfold L Reheat.distance
    rw [one_mul]
    exact Nat.floor_le (inv_pos.mpr (a i).property).le
  have hcut : (L : ℝ) * m (b i) ≤ 1 :=
    (mul_le_mul_of_nonneg_right hl (m_nonneg (Length.in_band (b i).property))).trans hm
  have ha : (a i).val * L ≤ 1 :=
    (mul_le_mul_of_nonneg_left hl (a i).property.le).trans_eq
      (mul_inv_cancel₀ (a i).property.ne')
  obtain ⟨k,hk,hk',hp⟩ := hpoint (b i) (tile (a i) y - tile (a i) x)
  have hr : n ≤ min k L := le_min hk hL
  have hd : radius (x-y) ≤ (a i).val * (6*k) := by
    have he := (Collision.cell_gap (a i) y x).trans
      (mul_le_mul_of_nonneg_left hk' (a i).property.le)
    rw [norm_sub_rev y x] at he
    exact (Collision.Ring.radius_le_two_norm _).trans
      ((mul_le_mul_of_nonneg_left he zero_le_two).trans_eq (by ring))
  have hx := ratio (hn.trans hk) (hn.trans hL) hα ha
    (radius_pos (sub_ne_zero.mpr hxy)) hd
  have ht : 1 ≤ (L : ℝ) / (min k L : ℕ) :=
    (one_le_div (Nat.cast_pos.mpr (hn.trans hr))).mpr (Nat.cast_le.mpr (min_le_right _ _))
  have hpow := Real.rpow_le_rpow_of_exponent_le ht
    (show 3/2-η ≤ α from le_max_right _ _)
  have hratio := (hh _ (b i).property _ _ hr (min_le_right _ _) hcut).2.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hpow.trans hx) hD.le)
      (hv.axial_nonneg _))
  have hbound := hp.trans (mul_le_mul_of_nonneg_left
    ((hv.regular.axial_antitone (min_le_left _ _)).trans hratio) hA.le)
  have hu : (z i).val^2 * axial (XY.freeState (b i)) L ≤ 2 := by
    simpa only [L, Reheat.distance, one_mul, meshRadius_eq_floor hf] using hi
  have hg' : 0 ≤ gap α x y := zero_le_one.trans (gap_one ..)
  refine (mul_le_mul_of_nonneg_left hbound (sq_nonneg _)).trans ?_
  rw [mul_pow, Real.sq_sqrt zero_le_two]
  calc
    _ = (2 * A * D * (6:ℝ)^α * gap α x y) *
        ((z i).val^2 * axial (XY.freeState (b i)) L) := by unfold gap; ring
    _ ≤ (2 * A * D * (6:ℝ)^α * gap α x y) * 2 :=
      mul_le_mul_of_nonneg_left hu (by positivity)
    _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Kernel
