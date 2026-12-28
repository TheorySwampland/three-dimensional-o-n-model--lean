module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Hankel
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Reciprocal
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Kernel.Cube
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Kernel.Position

/-! The first-harmonic axial readings on disjoint lattice shells
are paid by the susceptibility of one box. After rescaling this
gives a summable sequence at zero in every critical cluster. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing

open Critical Filter NonGaussian Threshold
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff box_card)
open Equator.Rigid (line factor calibration tendsto_axial line_order)
open scoped Topology

variable {ν : Collision.State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}

private theorem axis_shell (hν : IsFreeBoundaryState betaChi ν) (r : ℕ) :
    (r : ℝ)^3 * axial ν (16*r) ≤ boxSum ν (16*r) - boxSum ν r := by
  by_cases hr : r = 0
  · simp [hr]
  have hs : Charge.Cube.right r ⊆ box (16*r) \ box r := by
    intro x hx
    have ht := (Charge.Cube.coord_right hx).1
    refine Finset.mem_sdiff.mpr ⟨Charge.Cube.subset_right (by omega) hx,fun h => ?_⟩
    have hh := (box_mem_iff _ _).mp h 0
    omega
  have h₀ : (r : ℝ)^3 ≤ (Charge.Cube.right r).card := by
    rw [Charge.Cube.card_right,box_card]
    exact_mod_cast Nat.pow_le_pow_left (by omega : r ≤ 2*r+1) 3
  have he := Finset.sum_sdiff (f := twoPoint ν)
    (Cut.box_subset (show r ≤ 16*r by omega))
  rw [boxSum,boxSum,← he,add_sub_cancel_right]
  refine (mul_le_mul_of_nonneg_right h₀ (axial_nonneg hν _)).trans ?_
  rw [← nsmul_eq_mul,← Finset.sum_const]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hs
    (fun _ _ _ => twoPoint_nonneg hν _))
  refine Finset.sum_le_sum fun x hx => Charge.twoPoint_axis_le hν ?_
  exact (Charge.Cube.l1_le (Charge.Cube.subset_right (le_refl (5*r)) hx)).trans (by omega)

private noncomputable def width (j : ℕ) : ℝ := ((16 : ℝ)^j)⁻¹

private theorem width_pos (j : ℕ) : 0 < width j := by unfold width; positivity

private theorem width_step (j : ℕ) : 16 * width (j+1) = width j := by
  simp only [width,pow_succ']
  field_simp

private noncomputable def reach (n j : ℕ) := ⌊width j * (n : ℝ)⌋₊

private theorem inside (n j : ℕ) : 16 * reach n (j+1) ≤ reach n j := by
  apply Nat.le_floor
  rw [Nat.cast_mul,Nat.cast_ofNat]
  have hp := width_pos (j+1)
  refine (mul_le_mul_of_nonneg_left (Nat.floor_le
    (show 0 ≤ width (j+1) * n by positivity)) (by norm_num : (0:ℝ) ≤ 16)).trans_eq ?_
  rw [← mul_assoc,width_step]

private theorem total (hν : IsFreeBoundaryState betaChi ν) (n k : ℕ) :
    ∑ j ∈ Finset.range k, (reach n (j+1) : ℝ)^3 * axial ν (16*reach n (j+1)) ≤
      boxSum ν n - boxSum ν (reach n k) := by
  induction k with
  | zero => simp [reach,width]
  | succ j ih =>
    rw [Finset.sum_range_succ]
    have hh := (axis_shell hν (reach n (j+1))).trans
      (sub_le_sub (boxSum_mono hν (inside n j)) le_rfl)
    linarith only [ih,hh]

private theorem integrated (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hQ : Q ∈ clusterLaws ν S f) :
    Summable (fun j => width (j+1)^3 * (2 * line Q (width j))) := by
  obtain ⟨n,hn,ht,hl⟩ := Equator.Law.reciprocal_cluster hν hS hf hQ
  obtain ⟨_,U,_,_,hc⟩ := calibration hν hS hf
  let w (i) := factor ν S f (n i) (hn i)
  let R (j i) := reach (n i) (j+1)
  let F (j i : ℕ) := ((R j i : ℝ) / n i)^3 * (w i * axial ν (16 * R j i))
  have hh (j : ℕ) : Tendsto (F j) atTop (𝓝 (width (j+1)^3 * (2 * line Q (width j)))) := by
    have hr : Tendsto (fun i => (R j i : ℝ) / n i) atTop (𝓝 (width (j+1))) :=
      (tendsto_nat_floor_mul_div_atTop (width_pos _).le).comp
        (tendsto_natCast_atTop_atTop.comp ht)
    refine (hr.pow 3).mul (tendsto_axial hν hS hf hn ht hl
      (m := fun i => 16 * R j i) (width_pos j) ?_)
    simpa only [width_step,Nat.cast_mul,Nat.cast_ofNat,mul_div_assoc] using hr.const_mul 16
  refine summable_of_sum_range_le (c := U) (fun j => mul_nonneg
    (pow_nonneg (width_pos _).le _) (mul_nonneg zero_le_two
      (line_order hν hS hf hQ (width_pos _) le_rfl).1)) fun k => ?_
  refine le_of_tendsto (tendsto_finsetSum (Finset.range k) (fun j _ => hh j)) ?_
  filter_upwards [hc n hn ht] with i hi
  have hp : 0 ≤ w i := sq_nonneg _
  have hv := (total hν (n i) k).trans (sub_le_self _ (boxSum_pos hν _).le)
  refine le_trans ?_ hi.2
  have he : ∑ j ∈ Finset.range k, F j i =
      w i * ((∑ j ∈ Finset.range k, (R j i : ℝ)^3 * axial ν (16 * R j i)) / (n i : ℝ)^3) := by
    rw [Finset.sum_div,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by unfold F; rw [div_pow]; ring
  rw [he]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hv (by positivity)) hp

/-- A summable sequence of physical two-point readings, without a power assumption. -/
theorem summable_line (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hQ : Q ∈ clusterLaws ν S f) :
    Summable (fun j : ℕ => (((16 : ℝ)^j)⁻¹)^3 * line Q ((16^j)⁻¹)) := by
  refine ((integrated hν hS hf hQ).mul_left (16^3/2 : ℝ)).congr fun j => ?_
  change _ = width j ^ 3 * line Q (width j)
  rw [← width_step j]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing
