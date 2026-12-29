module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Low.Plane.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Low.Plane.Saving
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Low.Signal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Bound the three errors of the reflected plane identity at the
exponent of the primary. The testing rows stay bounded, the opposite
layers lose one power and the surface error has its spare power. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Low

open Critical MeasureTheory Filter Stress Reference Meet.Reading Finset
open Equator.Rigid (normalizedLaw normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open QFTInfra.Foundation (Point radius)
open Letter.Packet.Field Letter.Packet.Field.Plane.Vertex
open Letter.Packet.Field.Plane (Tangent site site_norm lift atSite plane_sum positive positive_mem
  weight_nonneg weight_sum_le reflectedLayer reflected_sum opposite error forecast price price_nonneg)
open Stress.Insertion.Radial (Eigen Lowest)
open Stress.Fixed.Construction.Mesh.Root (embed)
open LocalTest (regular)
open Meet.Restart.Layer (slice_summable slice_hasSum)
open scoped Topology RealInnerProductSpace Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ d : ℝ} {m : ℕ} {v : Model Q Δ m A}
    {F : regular v.fixed} {z : space Q Δ} (h : Joint Q)
local notation "G" => magneticExtension (normalizedKernel Q)

theorem horizontal_low (h₁ : 1 < d) (hd : d ≤ 3) (hz : Eigen G Δ d z) (hl : Lowest z)
    (s : Radial.System Q Δ) :
    ∃ B ≥ (0:ℝ), ∀ t M, ‖Field.Plane.row M (face s h z t)‖ ≤ B := by
  obtain ⟨_,_,hs⟩ := plane_sum (p := 2*d) (by linarith only [h₁])
  have hd₀ : 0 ≤ d := zero_le_one.trans h₁.le
  let D := (2*unit.val+2)^6 * ‖z‖ * ‖insertion s h z 0 unit‖
  have hD : 0 ≤ D := by
    have : 0 < unit.val := unit.property
    unfold D
    positivity
  have hc : Summable (fun y : Tangent =>
      ⟪insertion s h z (embed (site 0 y)) unit,insertion s h z 0 unit⟫) := by
    refine ((hs 1 le_rfl).1.mul_left (D*2^(2*d))).of_norm_bounded_eventually ?_
    have ht : Tendsto (fun y : Tangent => ‖y‖) cofinite atTop := by
      rw [← cocompact_eq_cofinite]
      exact tendsto_norm_cocompact_atTop
    filter_upwards [ht.eventually (eventually_ge_atTop 1)] with y hy
    have hr := lateral y
    have hp := zero_lt_one.trans_le (hy.trans hr)
    have he := far_cost s h hd₀ hd hz hl (insertion_inside s h z 0 unit) (embed (site 0 y))
    rw [abs_mul,abs_of_pos (Real.rpow_pos_of_pos hp _)] at he
    rw [Real.norm_eq_abs]
    refine ((le_div_iff₀' (Real.rpow_pos_of_pos hp _)).mpr he).trans ?_
    have hq : 0 < 1+‖y‖ := by positivity
    have hu : (1+‖y‖)/2 ≤ radius (embed (site 0 y)) := by linarith only [hy,hr]
    have hw := Real.rpow_le_rpow_of_nonpos (half_pos hq) hu
      (show -(2*d) ≤ 0 by linarith only [hd₀])
    rw [Real.div_rpow hq.le zero_le_two,div_eq_mul_inv,← Real.rpow_neg zero_le_two,neg_neg] at hw
    rw [div_eq_mul_inv,← Real.rpow_neg hp.le]
    refine (mul_le_mul_of_nonneg_left hw hD).trans_eq ?_
    ring
  obtain ⟨B,hB,hb⟩ := all_rows (E := Radial.Ambient Q) hc
  exact ⟨B,hB,fun t => hb _ (face_pair s h z t)⟩

theorem translated_low (h₀ : 0 ≤ d) (hd : d ≤ 3) (hz : Eigen G Δ d z) (hl : Lowest z)
    (F : regular v.fixed) {t : ℕ} (ht : 1 ≤ t) {j : ℤ} (hj : j ≤ 0)
    (n : ℕ) (y : Tangent) :
    |radius (spot t 0 y)^(2*d) *
      ⟪lift v (atSite v (piece F n) j y).val,face v.system h z t 0⟫| ≤
      charge z * (Orbit.weight 6 n * ‖(piece F n).val‖) := by
  rw [point_pair h v,sub_zero]
  have h₁ : 0 ≤ radius (spot t 0 y) := Real.sqrt_nonneg _
  have h₂ : 0 ≤ radius (spot t j y) := Real.sqrt_nonneg _
  have hr : radius (spot t 0 y) ≤ 8 * radius (spot t j y) := by
    have he := upper_distance ht (le_refl (0:ℤ)) y
    rw [norm_zero,add_zero] at he
    linarith only [he,lower_distance t hj y,norm_nonneg j]
  have hc := layer_cost h h₀ hd hz hl (piece_local F n) (spot t j y)
  rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg h₁ _)]
  rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg h₂ _)] at hc
  have hw := Real.rpow_le_rpow h₁ hr (show 0 ≤ 2*d by linarith only [h₀])
  rw [Real.mul_rpow (by norm_num) h₂] at hw
  have h₈ : (8:ℝ)^(2*d) ≤ 8^6 := by
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (show 2*d ≤ ((6:ℕ):ℝ) by push_cast; linarith only [hd])).trans_eq ?_
    exact Real.rpow_natCast _ _
  refine (mul_le_mul_of_nonneg_right hw (abs_nonneg _)).trans ?_
  rw [mul_assoc,charge,mul_assoc]
  exact mul_le_mul h₈ hc (by positivity) (by positivity)

theorem reflected_low (h₀ : 0 ≤ d) (hd : d ≤ 3) (hz : Eigen G Δ d z) (hl : Lowest z)
    (F : regular v.fixed) {t : ℕ} (ht : 1 ≤ t) (L n : ℕ) (y : Tangent) :
    |radius (spot t 0 y)^(2*d) *
      ⟪lift v (reflectedLayer v F L n y).val,face v.system h z t 0⟫| ≤
      charge z * (Orbit.weight 7 n * ‖(piece F n).val‖) := by
  let c := charge z * (Orbit.weight 6 n * ‖(piece F n).val‖)
  have hc : 0 ≤ c := mul_nonneg (charge_nonneg z)
    (mul_nonneg (zero_le_one.trans (Orbit.weight_one ..)) (norm_nonneg _))
  simp only [reflectedLayer,Submodule.coe_sum,Submodule.coe_smul_of_tower,map_sum,map_smul,
    sum_inner,real_inner_smul_left,mul_sum]
  refine (abs_sum_le_sum_abs ..).trans ?_
  have he (j : ℤ) (hj : j ∈ positive L) : 1-j ≤ 0 :=
    sub_nonpos.mpr (positive_mem.mp hj).2
  refine (sum_le_sum (g := fun j => Field.Plane.weight L j * c) ?_).trans ?_
  · intro j hj
    rw [mul_left_comm,abs_mul,abs_of_nonneg (weight_nonneg L j)]
    exact mul_le_mul_of_nonneg_left
      (translated_low h h₀ hd hz hl F ht (he j (mem_filter.mp hj).1) n y) (weight_nonneg _ _)
  rw [← sum_mul]
  refine (mul_le_mul_of_nonneg_right
    ((weight_sum_le L n).trans (le_add_of_nonneg_right zero_le_one)) hc).trans_eq ?_
  unfold c Orbit.weight
  ring

theorem opposite_low (h₁ : 1 < d) (hd : d ≤ 3) (hz : Eigen G Δ d z) (hl : Lowest z)
    (hF : F ∈ v.U.Sym v.fixed) :
    ∃ D ≥ (0:ℝ), ∀ t : ℕ, 1 ≤ t → ∀ L : ℕ, ∀ᶠ M in atTop,
      |⟪lift v (Field.Plane.row M (opposite v F L)).val,
        Field.Plane.row M (face v.system h z t)⟫| ≤ D * (t:ℝ)^(2-2*d) := by
  have h₀ : 0 ≤ d := zero_le_one.trans h₁.le
  obtain ⟨B,hB,hb⟩ := layer_low (p := 2*d) (by linarith only [h₁])
    (mul_nonneg (charge_nonneg z) (price_nonneg v F 7))
  refine ⟨B+1,add_nonneg hB zero_le_one,fun t ht L => ?_⟩
  have hc (y : Tangent) : |⟪lift v (opposite v F L y).val,face v.system h z t 0⟫| ≤
      charge z * price v F 7 * radius (spot t 0 y)^(-(2*d)) := by
    have hr : 0 < radius (spot t 0 y) :=
      (Nat.cast_pos.mpr (show 0 < t from ht)).trans_le (height t le_rfl y)
    let q := radius (spot t 0 y)^(2*d)
    have hq : 0 < q := Real.rpow_pos_of_pos hr _
    let T := (innerSL ℝ (face v.system h z t 0)).comp (lift v)
    have hs := (T.hasSum (reflected_sum v hF L y)).mul_left q
    have hw := (slice_summable v.fixed F 7).hasSum.mul_left (charge z)
    rw [Real.rpow_neg hr.le,← div_eq_mul_inv,le_div_iff₀ hq,mul_comm,← abs_of_pos hq,
      ← abs_mul,real_inner_comm,← Real.norm_eq_abs]
    refine hs.norm_le_of_bounded hw ?_
    intro n
    change ‖q * ⟪face v.system h z t 0,lift v (reflectedLayer v F L n y).val⟫‖ ≤ _
    rw [Real.norm_eq_abs,real_inner_comm]
    exact reflected_low h h₀ hd hz hl F ht L n y
  obtain ⟨hs,hd'⟩ := hb t ht 0 le_rfl _ hc
  have hm := (scan h v z t (lift v) _ (regular_opposite v F L) hs).abs
  have ht' : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
  exact (hm.eventually (gt_mem_nhds (hd'.trans_lt (mul_lt_mul_of_pos_right (lt_add_one B)
    (Real.rpow_pos_of_pos ht' _))))).mono fun _ hM => hM.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Low
end
