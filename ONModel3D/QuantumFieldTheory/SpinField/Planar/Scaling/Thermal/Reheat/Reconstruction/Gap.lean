module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Ratio
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Deficit.Geometry
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Mass.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Deficit

/-! At a single temperature the transverse bound controls the plateau
cumulant in terms of the axial two-point value measured in the same
unit. Both sides have degree four. The estimate survives all positive
changes of unit, including those depending on the row. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian NonGaussian.Mesh
open Critical.Drop (axial)
open Length (Band input in_band first)
open Length.Newton.Deficit (shell shell_lower between square_le)
open Current (standardCurvature BoundedTwist)
open scoped Topology

theorem deficit_le (b : Band) (a : Spacing) (ha' : a.val ≤ 1) :
    amplitude (XY.freeState b) (meshRadius a)^4 * boxDeficit (XY.freeState b) (meshRadius a) ≤
      -fourthCumulant (sample b a) first (fun _ => plateau) := by
  let ν := XY.freeState b
  let R := meshRadius a
  have hR : meshRadius a = R := rfl
  have hi := input b
  have hg := hi.positive.twoPoint_nonneg
  have hp := amplitude_pos hg (meshRadius_pos a)
  have hone (x : ↥(box R)) : sampleCoeff ν a plateau x.val = amplitude ν R := by
    have hmem : x.val ∈ box (2 * meshRadius a) := by
      rw [hR]
      have hz : (0 : Site) ∈ box R := by simp [box, Fintype.mem_piFinset]
      simpa only [add_zero] using add_mem_double_box x.property hz
    rw [sampleCoeff, plateau_sample ha' hmem, mul_one, hR]
  have ha (x : Site) : 0 ≤ sampleCoeff ν a plateau x := mul_nonneg hp.le (plateau_nonneg _)
  have hF := normalized_of_lattice (isLatticeField (N := 2) (varianceUnit ν hg))
  have hs := (hi.hasSum_cumulant hF ha' (fun _ => plateau)).neg
  have hle := hs.summable.sum_le_tsum (Finset.univ.map (tupleEmbedding 4 (box R)))
    (fun x _ => neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos
      (Finset.prod_nonneg fun _ _ => ha _)
      (free_latticeCumulant_nonpos (in_band b.property).1.le x)))
  rw [hs.tsum_eq, Finset.sum_map] at hle
  refine le_trans ?_ hle
  rw [boxDeficit_eq_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  have he : (∏ i, sampleCoeff ν a plateau (tupleEmbedding 4 (box R) x i)) =
      amplitude ν R ^ 4 := by
    change (∏ i, sampleCoeff ν a plateau (x i).val) = _
    simp only [hone, Fin.prod_const]
  rw [mul_neg]
  exact le_of_eq (by rw [← he]; rfl)

private theorem shell_bound {C : ℝ} (hC : 0 < C) (b : Band) (R : ℕ) (hR : 64 ≤ R)
    (hb : standardCurvature (R/32) ≤ C) :
    ((↑(R/32 : ℕ) : ℝ)^6 * axial (XY.freeState b) R)^2 ≤
      16 * C * boxDeficit (XY.freeState b) R := by
  have hr : 2 ≤ R / 32 := by omega
  have hl := shell_lower (r := R/32) (R := R) b (by omega)
  have hp : 0 < axial (XY.freeState b) R := free_axial_pos (in_band b.property).1 _
  have hn : 0 < ((R/32 : ℕ) : ℝ)^6 * axial (XY.freeState b) R := by positivity
  exact (pow_le_pow_left₀ hn.le hl 2).trans
    (square_le b (Cut.box_subset (by omega : R/32 ≤ R))
      (show shell (R/32) ⊆ box R from Finset.sdiff_subset.trans
        (Cut.box_subset (by omega : 8 * (R/32) ≤ R))) (Finset.Subset.refl _)
      (fun _ hx => (Finset.mem_sdiff.mp hx).2) hr hC hb (hn.trans_le hl))

private theorem box_bound {C : ℝ} (hC : 0 < C) (b : Band) (a : Spacing)
    (ha : a.val ≤ 1) (hR : 64 ≤ meshRadius a)
    (hb : standardCurvature (meshRadius a / 32) ≤ C) :
    ((1/128 : ℝ)^6 * ((weight b a).val^2 * axial (XY.freeState b) (meshRadius a)))^2 ≤
      16 * C * -fourthCumulant (sample b a) first (fun _ => plateau) := by
  let R := meshRadius a
  let r := R / 32
  let ν := XY.freeState b
  have hx : (R : ℝ) ≤ 64 * (r : ℝ) := by
    exact_mod_cast (show R ≤ 64 * r by unfold r R; omega)
  have hr : 1/128 ≤ a.val * (r : ℝ) := by
    have he : 1/2 ≤ a.val * (R : ℝ) := half_le_radius a
    linarith only [he, mul_le_mul_of_nonneg_left hx a.property.le]
  have hp : 0 < axial ν R := free_axial_pos (in_band b.property).1 _
  have hw : 0 < (weight b a).val := (weight b a).property
  have he : a.val ^ 3 * (weight b a).val = amplitude ν R :=
    cell_volume_mul_unit (input b).positive.twoPoint_nonneg a
  calc
    _ ≤ ((a.val * (r : ℝ)) ^ 6 * ((weight b a).val ^ 2 * axial ν R)) ^ 2 := by
      have h0 : 0 ≤ (1/128:ℝ)^6 * ((weight b a).val^2 * axial ν R) := by positivity
      exact pow_le_pow_left₀ h0
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hr 6) (by positivity)) 2
    _ = amplitude ν R ^ 4 * ((r : ℝ)^6 * axial ν R)^2 := by rw [← he]; ring
    _ ≤ amplitude ν R ^ 4 * (16 * C * boxDeficit ν R) :=
      mul_le_mul_of_nonneg_left (shell_bound hC b R hR hb) (by positivity)
    _ ≤ _ := by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (deficit_le b a ha) (by positivity)

theorem axial_bound {S : LatticeFamily} (hS : IsRawField S) {C : ℝ} (hC : 0 < C)
    (b : Band) (a : Spacing) (z : Spacing → Spacing)
    (ha : a.val ≤ 1) (hR : 64 ≤ meshRadius a)
    (hb : standardCurvature (meshRadius a / 32) ≤ C) :
    ((1/128 : ℝ)^6 * ((z a).val^2 * axial (XY.freeState b) (meshRadius a)))^2 ≤
      16 * C * -fourthCumulant (law (XY.freeState b) S z a) first (fun _ => plateau) := by
  rw [law_change _ hS (weight b) z a, law_sample hS b a, fourthCumulant_map_smul,
    ← mul_neg, mul_left_comm (16 * C)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (box_bound hC b a ha hR hb) (by positivity))
  have hw : 0 < (weight b a).val := (weight b a).property
  exact le_of_eq (by field_simp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction
