module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Realization
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Cut

/-! Conversion to a genuine moving-temperature box unit. The lower
comparison reads the unit axial observation, and the other direction
uses the length-window density bound. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat

open Critical Filter MeasureTheory NonGaussian StatisticalMechanics.PhaseDiagram
open Critical.Drop (axial)
open scoped Topology

open Length (Band input)

variable {S : LatticeFamily} {P : FieldLaw 2} {a z : ℕ → Spacing} {b : ℕ → Band}
  {η c C : ℝ}

theorem half_le_radius (a : Spacing) : 1 / 2 ≤ a.val * meshRadius a := by
  have hp : 0 < (meshRadius a : ℝ) := Nat.cast_pos.mpr (meshRadius_pos a)
  have h := (inv_le_iff_one_le_mul₀ hp).mp (inv_meshRadius_le a)
  linarith only [h]

theorem Realization.nondegenerate (h : Realization S b a z P) (hS : IsRawField S) :
    IsNondegenerate P := by
  refine (lower_of_axial (y := fun i => meshRadius (a i)) hS h.fine h.field
    (Eventually.of_forall fun i => input (b i))
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (Eventually.of_forall fun _ => half_le_radius _) ?_).nondegenerate
  exact h.unit.eventually_const_le (by norm_num)

theorem Realization.window (h : Realization S b a z P) :
    ∀ᶠ i in atTop, (meshRadius (a i) : ℝ) * m (b i) ≤ 1 := by
  filter_upwards [Tendsto.eventually_le_const zero_lt_one h.fine,
    h.mass.eventually_le_const zero_lt_one] with i hi hm
  rw [meshRadius_eq_floor hi]
  exact (mul_le_mul_of_nonneg_right (Nat.floor_le (inv_nonneg.mpr (a i).property.le))
    (m_nonneg (Length.in_band (b i).property))).trans hm

/-- The comparison constant is chosen before the mesh, temperature
sequence, normalization, and limiting law. -/
theorem Growth.bound (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) (S : LatticeFamily) :
    ∃ D > (0 : ℝ), ∀ (b : ℕ → Band) (a z : ℕ → Spacing) (Y : FieldLaw 2),
      Realization S b a z Y → BoxBound (fun i => XY.freeState (b i)) a (fun i _ => z i) D := by
  obtain ⟨N, d, _, hd, hden⟩ := hg.density hη hc
  refine ⟨2 / d, by positivity, fun b a z Y h => ?_⟩
  refine box_bound_of_density h.fine (Eventually.of_forall fun i => input (b i))
    hd ?_ (h.unit.eventually_le_const one_lt_two)
  filter_upwards [h.window, (meshRadius_tendsto h.fine).eventually_ge_atTop N] with i hi hj
  exact hden _ (b i).property _ hj hi

/-- Convert the entire field to the row's own box normalization on a
subsequence, including all mixed moments. The relative amplitude is
strictly positive. -/
theorem Realization.box (h : Realization S b a z P) (hS : IsRawField S)
    (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) :
    ∃ (k : ℕ → ℕ) (r : ℝ), StrictMono k ∧ 0 < r ∧
      HasFieldLimit atTop (fun i => law (XY.freeState (b (k i))) S
        (varianceUnit _ (input (b (k i))).positive.twoPoint_nonneg) (a (k i)))
        (P.map (fun ω => r • ω)) := by
  let w (i : ℕ) := varianceUnit _ (input (b i)).positive.twoPoint_nonneg
  let v (i : ℕ) := (w i (a i)).val / (z i).val
  let L := gridDecayConstant * ((1/2 : ℝ)⁻¹ ^ 3 + (1/2 : ℝ)⁻¹)
  have hu : ∀ᶠ i in atTop, v i ∈ Set.Icc 0 (Real.sqrt (2 * L)) := by
    filter_upwards [h.unit.eventually_const_le (by norm_num : (1:ℝ)/2 < 1)] with i hi
    refine ⟨(div_pos (w i (a i)).property (z i).property).le, Real.le_sqrt_of_sq_le ?_⟩
    unfold v
    rw [div_pow, div_le_iff₀ (sq_pos_of_pos (z i).property)]
    have hu' : (w i (a i)).val ^ 2 * axial (XY.freeState (b i)) (meshRadius (a i)) ≤ L :=
      box_axial_le (input (b i)) (by norm_num : (0:ℝ) < 1/2) (half_le_radius _)
    linarith only [mul_le_mul_of_nonneg_left hi (sq_nonneg (w i (a i)).val),
      mul_le_mul_of_nonneg_right hu' (sq_nonneg (z i).val)]
  obtain ⟨r, hr, k, hk, ht⟩ := isCompact_Icc.tendsto_subseq' hu.frequently
  obtain ⟨D, _, hb⟩ := hg.bound hη hc S
  have h₁ : 1 ≤ D * r ^ 2 := by
    refine ge_of_tendsto ((ht.pow 2).const_mul D) ?_
    filter_upwards [hk.tendsto_atTop.eventually (hb b a z P h)] with i hi
    obtain ⟨_, hle⟩ := hi
    rw [Function.comp_apply]
    unfold v
    rw [div_pow, ← mul_div_assoc,
      one_le_div (sq_pos_of_pos (z (k i)).property)]
    exact hle
  have hp := hr.1.lt_of_ne fun he => by rw [← he] at h₁; norm_num at h₁
  have hl : HasFieldLimit atTop
      (fun i => law (XY.freeState (b (k i))) S (fun _ => z (k i)) (a (k i))) P := by
    refine ⟨h.field.1.comp hk.tendsto_atTop, fun n f => ?_⟩
    obtain ⟨hf, hi, ht'⟩ := h.field.2 n f
    exact ⟨hf, fun i => hi (k i), ht'.comp hk.tendsto_atTop⟩
  refine ⟨k, r, hk, hp, ?_⟩
  have he (i : ℕ) := law_change (XY.freeState (b (k i))) hS (fun _ => z (k i))
    (varianceUnit _ (input (b (k i))).positive.twoPoint_nonneg) (a (k i))
  simp_rw [he]
  exact fieldLimit_map_smul hl ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat
