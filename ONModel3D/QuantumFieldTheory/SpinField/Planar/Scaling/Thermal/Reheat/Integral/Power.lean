module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Integral.Grid
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Envelope
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Cut

/-! The inverse-square majorant in the moving physical units.
We use the axial comparison only below the inverse-mass cutoff.
Points farther apart are handled by monotonicity on that same row. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Integral

open Critical Filter MeasureTheory NonGaussian StatisticalMechanics.PhaseDiagram
open Critical.Drop (axial)
open QFTInfra.Foundation (Point)
open Length (Band)
open Length.Return (Active)
open Collision (cell cell_gap)
open scoped Topology

variable {S : LatticeFamily} {P : FieldLaw 2} {η c C : ℝ}
    {a z : ℕ → Spacing} {b : ℕ → Band}

theorem grid (h : Realization S b a z P) (hS : IsRawField S) (hg : Growth η c C)
    (hη : 0 < η) (hc : 0 < c) (hC : 0 < C) :
    ∃ B > (0:ℝ), ∀ᶠ i in atTop, ∀ x y : Point 2, x ≠ y →
      (z i).val ^ 2 * twoPoint (XY.freeState (b i)) (cell (a i) y - cell (a i) x) ≤
        edge B (x,y) := by
  obtain ⟨n,_,D,hn,_,hD,hh⟩ := hg.axial_bounds hη hc hC
  obtain ⟨A,hA,ha⟩ := point hn
  have hu := h.axis hS hg hη hc one_pos
  rw [h.profile_one hS hg hη hc] at hu
  refine ⟨A * D * 9 * 2,by positivity,?_⟩
  filter_upwards [hu.eventually_le_const one_lt_two,h.mass.eventually_le_const zero_lt_one,
    (distance_top h.fine one_pos).eventually_ge_atTop n] with i hi hm hL x y hxy
  let L := distance (a i) 1
  have hv := Active.band (b i)
  have hp := inv_pos.mpr (a i).property
  have hl : (L:ℝ) ≤ (a i).val⁻¹ := by
    unfold L
    rw [distance,one_mul]
    exact Nat.floor_le hp.le
  have hcut : (L:ℝ) * m (b i) ≤ 1 :=
    (mul_le_mul_of_nonneg_right hl (m_nonneg (Length.in_band (b i).property))).trans hm
  have he : (a i).val * L ≤ 1 :=
    (mul_le_mul_of_nonneg_left hl (a i).property.le).trans_eq (mul_inv_cancel₀ (a i).property.ne')
  obtain ⟨k,hk,hk',hz⟩ := ha (b i) (cell (a i) y - cell (a i) x)
  have hr : n ≤ min k L := le_min hk hL
  have hx := ratio (hn.trans hk) (hn.trans hL) he (norm_sub_pos_iff.mpr hxy.symm)
    ((cell_gap (a i) y x).trans (mul_le_mul_of_nonneg_left hk' (a i).property.le))
  rw [norm_sub_rev y x] at hx
  have ht : 1 ≤ (L:ℝ) / (min k L : ℕ) :=
    (one_le_div (Nat.cast_pos.mpr (hn.trans hr))).mpr (Nat.cast_le.mpr (min_le_right _ _))
  have hpow := Real.rpow_le_rpow_of_exponent_le ht (show 3/2-η ≤ (2:ℝ) by linarith)
  rw [Real.rpow_two] at hpow
  have hratio := (hh _ (b i).property _ _ hr (min_le_right _ _) hcut).2.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hpow.trans hx) hD.le)
      (hv.axial_nonneg _))
  have hpoint := hz.trans (mul_le_mul_of_nonneg_left
    ((hv.regular.axial_antitone (min_le_left _ _)).trans hratio) hA.le)
  refine (mul_le_mul_of_nonneg_left hpoint (sq_nonneg _)).trans ?_
  have hi' : (z i).val ^ 2 * axial (XY.freeState (b i)) L ≤ 2 := hi
  have hbound := mul_le_mul_of_nonneg_left hi'
    (show 0 ≤ A * D * 9 * (1+‖x-y‖ ^ (-(2:ℝ))) by positivity)
  simp only [edge]
  linarith only [hbound]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Integral
