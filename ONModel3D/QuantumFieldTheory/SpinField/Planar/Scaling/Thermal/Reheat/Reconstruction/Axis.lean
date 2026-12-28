module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Position
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Reflected

/-! The variance of a single plateau bounds the physical field unit
relative to the box unit. This gives an estimate on the entire original
sequence even when no uniform susceptibility comparison is known. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat

open Critical Filter MeasureTheory NonGaussian StatisticalMechanics.PhaseDiagram
open Length (Band input)
open QFTInfra.Foundation
open scoped Topology

variable {S : LatticeFamily} {P : FieldLaw 2} {a z : ℕ → Spacing} {b : ℕ → Band}

private theorem variance_lower (hS : IsRawField S) {β : Band} {A : Spacing} (ha : A.val ≤ 1) :
    1/2 ≤ ((Reconstruction.weight β A).val * probeNorm (XY.freeState β) S plateau A)^2 := by
  have hi := input β
  have hg := hi.positive.twoPoint_nonneg
  let n := meshRadius A
  have h0 : (0 : Site) ∈ box n := by simp [box,Fintype.mem_piFinset]
  have hF := lattice_scaled hS (Reconstruction.weight β)
  have h := pair_lower_of_plateau hi.symmetric hi.reflected.stationary (hg := hg) hF A 0
    plateau plateau plateau_nonneg plateau_nonneg (box n) (box n) (by
      intro x hx d hd
      have hx' : x ∈ box (2*n) := by simpa using add_mem_double_box hx h0
      rw [plateau_sample ha hx',plateau_sample ha (add_mem_double_box hx hd),one_mul])
  simp only [← sq] at h
  rw [← second_law _ hS]
  have he := hF.power_integral (XY.freeState β) A (componentTest 0 plateau) 2
  rw [law, he]
  refine le_trans ?_ h
  norm_num only [show ((2 : ℕ+) : ℝ) = 2 by norm_num]
  apply div_le_div_of_nonneg_right _ zero_le_two
  have hcard : (n : ℝ)^3 ≤ (box n).card := by exact_mod_cast cube_le_card_box n
  have heq := amplitude_sq_mul hg (meshRadius_pos A)
  have hmul := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hcard (susceptibility_pos hg n).le)
    (sq_nonneg (amplitude (XY.freeState β) n))
  change amplitude (XY.freeState β) n ^ 2 * ((n : ℝ)^3 * susceptibility (XY.freeState β) n)
    = 1 at heq
  rw [heq] at hmul
  exact hmul

theorem Realization.boxBound (h : Realization S b a z P) (hS : IsRawField S) :
    ∃ D > (0 : ℝ), BoxBound (fun j => XY.freeState (b j)) a (fun j _ => z j) D := by
  let V := ∫ ω, (ω (componentTest 0 plateau)) ^ 2 ∂P.toMeasure
  have hV : 0 ≤ V := integral_nonneg fun _ => sq_nonneg _
  refine ⟨2*(V+1),by positivity,?_⟩
  have ht := (h.field.2 2 (fun _ => componentTest 0 plateau)).2.2
  simp only [mixedMoment,Fin.prod_const] at ht
  filter_upwards [ht.eventually_le_const (show V < V+1 by linarith),
    Tendsto.eventually_le_const zero_lt_one h.fine] with j hj ha
  refine ⟨input (b j),?_⟩
  rw [second_law _ hS, mul_pow] at hj
  have hl := variance_lower hS (β := b j) ha
  rw [mul_pow] at hl
  let w := (Reconstruction.weight (b j) (a j)).val
  change (z j).val ^ 2 ≤ 2 * (V+1) * w ^ 2
  linarith only [mul_le_mul_of_nonneg_left hl (sq_nonneg (z j).val),
    mul_le_mul_of_nonneg_left hj (sq_nonneg w)]

theorem Realization.axis_all (h : Realization S b a z P) (hS : IsRawField S)
    {r : ℝ} (hr : 0 < r) :
    Tendsto (fun i => observation (b i) (a i) (z i) r) atTop (𝓝 (profile P r)) := by
  obtain ⟨D,hD,hb⟩ := h.boxBound hS
  have hx : (Pi.single 0 r : Point 2) ≠ 0 := fun he =>
    hr.ne' (by simpa using congrFun he 0)
  exact (moving_limit hS h.fine hD hb h.field hx
    (position_axis (y := fun i => distance (a i) r) (distance_limit h.fine hr))).1

theorem Realization.axis_one (h : Realization S b a z P) (hS : IsRawField S) :
    profile P 1 = 1 := by
  refine tendsto_nhds_unique_of_eventuallyEq (h.axis_all hS zero_lt_one) h.unit ?_
  filter_upwards [Tendsto.eventually_le_const zero_lt_one h.fine] with i hi
  simp only [observation, distance, one_mul, meshRadius_eq_floor hi]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat
