module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Integral.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Integral.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Trace.Limit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Envelope
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Trace.Grid

/-! A transverse majorant and the two-point limit hold uniformly on the thermal lattice sequence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Slab

open Critical Filter MeasureTheory NonGaussian QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open Collision (grid cell cell_gap rounded rounded_dist measurable_grid measurable_rounded tendsto_rounded)
open Critical.Drop (axial)
open Length.Return (Active)
open Equator.Rigid.Special.Axis.Margin (pinPoint)
open Equator.Rigid.Special.Axis.Reading (event)
open scoped Topology ContDiff

variable {S : LatticeFamily} {Q : FieldLaw 2} {η c C : ℝ}
    {a z : ℕ → Spacing} {u : ℕ → Length.Band}

theorem transverse_grid (h : Reheat.Realization S u a z Q) (hS : IsRawField S)
    (hG : Growth η c C) (hη : 0 < η) (hc₀ : 0 < c) (hC : 0 < C) :
    ∃ B > (0:ℝ), ∀ᶠ i in atTop, ∀ (x y : Point 2) (d : ℝ), 0 < d → d ≤ 2 * ‖x-y‖ →
      |grid (XY.freeState (u i)) (fun _ => z i) (a i) x y| ≤ B * (1 + d ^ (-(3/2:ℝ))) := by
  obtain ⟨n,_,D,hn,_,hD,hh⟩ := hG.axial_bounds hη hc₀ hC
  obtain ⟨A,hA,ha⟩ := Integral.point hn
  have hu := h.axis hS hG hη hc₀ one_pos
  rw [h.profile_one hS hG hη hc₀] at hu
  refine ⟨A * D * (6:ℝ)^(3/2:ℝ) * 2,by positivity,?_⟩
  filter_upwards [hu.eventually_le_const one_lt_two,h.mass.eventually_le_const zero_lt_one,
    (distance_top h.fine one_pos).eventually_ge_atTop n] with i hi hm hL x y d hd hxy
  let L := distance (a i) 1
  have hv := Active.band (u i)
  have hp := inv_pos.mpr (a i).property
  have hl : (L:ℝ) ≤ (a i).val⁻¹ := by
    unfold L
    rw [distance,one_mul]
    exact Nat.floor_le hp.le
  have hcut : (L:ℝ) * m (u i) ≤ 1 :=
    (mul_le_mul_of_nonneg_right hl (m_nonneg (Length.in_band (u i).property))).trans hm
  have he : (a i).val * L ≤ 1 :=
    (mul_le_mul_of_nonneg_left hl (a i).property.le).trans_eq (mul_inv_cancel₀ (a i).property.ne')
  obtain ⟨k,hk,hk',hz⟩ := ha (u i) (cell (a i) x - cell (a i) y)
  have hr : n ≤ min k L := le_min hk hL
  have hx := Equator.Rigid.Special.Axis.Trace.ratio (hn.trans hk) (hn.trans hL) hd (by
    have h₁ := (cell_gap (a i) x y).trans (mul_le_mul_of_nonneg_left hk' (a i).property.le)
    have h₂ := mul_le_mul_of_nonneg_left (hxy.trans
      (mul_le_mul_of_nonneg_left h₁ (by norm_num))) (Nat.cast_nonneg (α := ℝ) L)
    rw [mul_comm (a i).val] at he
    linarith only [h₂,mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α := ℝ) k)])
  have ht : 1 ≤ (L:ℝ) / (min k L : ℕ) :=
    (one_le_div (Nat.cast_pos.mpr (hn.trans hr))).mpr (Nat.cast_le.mpr (min_le_right _ _))
  have hpow := Real.rpow_le_rpow_of_exponent_le ht (show 3/2-η ≤ (3/2:ℝ) from sub_le_self _ hη.le)
  have hratio := (hh _ (u i).property _ _ hr (min_le_right _ _) hcut).2.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hpow.trans hx) hD.le)
      (hv.axial_nonneg _))
  have hpoint := hz.trans (mul_le_mul_of_nonneg_left
    ((hv.regular.axial_antitone (min_le_left _ _)).trans hratio) hA.le)
  rw [grid,abs_of_nonneg (mul_nonneg (sq_nonneg _) (hv.twoPoint_nonneg _))]
  refine (mul_le_mul_of_nonneg_left hpoint (sq_nonneg _)).trans ?_
  have hi' : (z i).val ^ 2 * axial (XY.freeState (u i)) L ≤ 2 := hi
  have hbound := mul_le_mul_of_nonneg_left hi'
    (show 0 ≤ A * D * (6:ℝ)^(3/2:ℝ) * (1+d ^ (-(3/2:ℝ))) by positivity)
  linarith only [hbound]

theorem grid_limit (h : Reheat.Realization S u a z Q) (hS : IsRawField S)
    {x y : Point 2} (hxy : x ≠ y) :
    Tendsto (fun i => grid (XY.freeState (u i)) (fun _ => z i) (a i) x y) atTop
      (𝓝 (2 * Equator.Magnetic.kernel Q 2 ![0,0] ![x,y])) := by
  let Y : Config 2 2 := ![x,y]
  have hi : Function.Injective Y := Matrix.injective_pair_iff_ne.mpr hxy
  have hv := Equator.Magnetic.rounded_limit h.fine (tendsto_const_nhds (x := Y))
  refine ((h.moving hS ![0,0] hi hv).const_mul 2).congr fun j => ?_
  have hf := Length.input (u j)
  rw [grid,← neg_sub (cell (a j) y) (cell (a j) x),(Active.band (u j)).twoPoint_neg,Threshold.twoPoint_eq]
  simp only [spinMoment,Fin.prod_univ_two,Y,Function.comp_apply,Matrix.cons_val_zero,Matrix.cons_val_one]
  erw [hf.symmetric.coordinate_pair hf.reflected.stationary 0 (cell (a j) x) (cell (a j) y)]
  norm_num only [show ((2:ℕ+):ℝ) = 2 by norm_num]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Slab
end
