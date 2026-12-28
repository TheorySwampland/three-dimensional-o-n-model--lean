module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Length
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Rotation.Point.Variation
import ONModel3D.QuantumFieldTheory.SpinField.Critical.GridDecay
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Cut
import Mathlib.Analysis.SpecificLimits.Basic

/-! Comparing an axial normalization with a row's own box normalization.
A single positive axial value gives the lower moment estimate even
before using the mass hypothesis or the strict growth bounds. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat

open Critical Filter MeasureTheory NonGaussian StatisticalMechanics.PhaseDiagram
open Critical.Drop (axial)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {p : RealTest} {T : ℕ → ℝ} {q : ℝ} {u : ℕ → ℕ} {Q P : FieldLaw 2}
variable {a : ℕ → Spacing} {ρ : ℕ → ProbabilityMeasure (SpinConfiguration 2)}
    {z : ℕ → Spacing → Spacing} {δ d D : ℝ} {y : ℕ → ℕ}

/-- A uniform off-diagonal upper bound in box units. -/
theorem box_axial_le {b : Spacing} {n : ℕ} (h : Mesh.Input ν)
    (hδ : 0 < δ) (hn : δ ≤ b.val * n) :
    (varianceUnit _ h.positive.twoPoint_nonneg b).val ^ 2 * axial ν n ≤
      gridDecayConstant * (δ⁻¹ ^ 3 + δ⁻¹) := by
  let x : Site := Pi.single 0 (n : ℤ)
  have hx : (n : ℝ) ≤ dist 0 x := by
    rw [dist_comm]
    simpa [x] using
      QFTInfra.LatticeMaximalCorrelation.coord_le_dist_zero x 0
  have hs := hn.trans (mul_le_mul_of_nonneg_left hx b.property.le)
  rw [← dist_sample_site] at hs
  have hu := grid_spinTwoPoint h.reflected h.symmetric h.positive.twoPoint_nonneg b 0 x hδ hs
  rw [sub_zero, ← cell_volume_mul_unit h.positive.twoPoint_nonneg, mul_pow, ← pow_mul,
    mul_assoc, mul_comm _ (b.val ^ 6)] at hu
  exact le_of_mul_le_mul_left hu (pow_pos b.property 6)

/-- The rounding error in the mesh radius only increases the normalized
box density. -/
theorem one_le_box_density {b : Spacing} (h : Mesh.Input ν) (hb : b.val ≤ 1) :
    1 ≤ (varianceUnit _ h.positive.twoPoint_nonneg b).val ^ 2 *
      NonGaussian.Threshold.boxDensity ν (meshRadius b) := by
  have hr : 0 < (meshRadius b : ℝ) := Nat.cast_pos.mpr (meshRadius_pos b)
  have ha : 0 < b.val := b.property
  have he := amplitude_sq_susceptibility h.positive.twoPoint_nonneg (meshRadius_pos b)
  have hm := pow_le_one₀ (mul_nonneg hr.le ha.le) (meshRadius_mul_le_one hb) (n := 6)
  rw [NonGaussian.Threshold.boxDensity, NonGaussian.Threshold.boxSum_eq]
  change 1 ≤ (amplitude ν (meshRadius b) / b.val ^ 3) ^ 2 *
      (susceptibility ν (meshRadius b) / (meshRadius b : ℝ) ^ 3)
  rw [div_pow, div_mul_div_comm, he, inv_pow]
  rw [mul_pow] at hm
  field_simp
  linarith only [hm]

/-- The distance and the heated two-point function each have a
positive lower bound in physical units. -/
theorem lower_of_axial (hS : IsRawField S) (ha : Vanishing a)
    (hl : HasFieldLimit atTop (fun j => law (ρ j) S (z j) (a j)) P)
    (hi : ∀ᶠ j in atTop, Mesh.Input (ρ j)) (hδ : 0 < δ) (hd : 0 < d)
    (hy : ∀ᶠ j in atTop, δ ≤ (a j).val * y j)
    (hg : ∀ᶠ j in atTop, d ≤ (z j (a j)).val ^ 2 * axial (ρ j) (y j)) :
    Lower P (gridDecayConstant * (δ⁻¹ ^ 3 + δ⁻¹) / d) := by
  have := gridDecayConstant_pos
  refine lower_of_box hS ha hl (by positivity) ?_
  filter_upwards [hi, hy, hg] with j h hj hk
  let w := (varianceUnit _ h.positive.twoPoint_nonneg (a j)).val
  refine ⟨h, ?_⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ hd]
  refine (mul_le_mul_of_nonneg_left hk (sq_nonneg w)).trans ?_
  rw [mul_left_comm, mul_comm ((z j (a j)).val ^ 2)]
  exact mul_le_mul_of_nonneg_right (box_axial_le h hδ hj) (sq_nonneg _)

/-- Inside the mass window, the lower estimate by the box density
gives the other direction of comparison with the box unit. -/
theorem box_bound_of_density (ha : Vanishing a)
    (hi : ∀ᶠ j in atTop, Mesh.Input (ρ j)) (hd : 0 < d)
    (hg : ∀ᶠ j in atTop, d * NonGaussian.Threshold.boxDensity (ρ j) (meshRadius (a j)) ≤
      axial (ρ j) (meshRadius (a j)))
    (hu : ∀ᶠ j in atTop, (z j (a j)).val ^ 2 * axial (ρ j) (meshRadius (a j)) ≤ D) :
    BoxBound ρ a z (D / d) := by
  filter_upwards [hi, hg, hu, Tendsto.eventually_le_const zero_lt_one ha] with j h hj hk hb
  let w := (varianceUnit _ h.positive.twoPoint_nonneg (a j)).val
  have hw : d ≤ w ^ 2 * axial (ρ j) (meshRadius (a j)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hj (sq_nonneg _))
    rw [mul_left_comm]
    exact le_mul_of_one_le_right hd.le (one_le_box_density h hb)
  refine ⟨h, ?_⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ hd]
  refine (mul_le_mul_of_nonneg_left hw (sq_nonneg _)).trans ?_
  rw [mul_left_comm, mul_comm D]
  exact mul_le_mul_of_nonneg_left hk (sq_nonneg _)

theorem eventually_input (hT : Tendsto T atTop atTop) (hq : 0 ≤ q)
    (ht : Tendsto u atTop atTop) : ∀ᶠ i in atTop, Mesh.Input (row T q (u i)) := by
  filter_upwards [eventually_band hT hq ht] with i hi
  exact Mesh.planar_input (Length.in_band hi).1 (hi.2.trans NonGaussian.Threshold.betaChi_le_critical)

/-- The field in the original critical probe unit is centered and has
positive second moment for each nonzero signed scalar test. -/
theorem nondegenerate (hS : IsRawField S)
    (h : HeatedLimit ν S p T q u Q P) (hT : Tendsto T atTop atTop) (hq : 0 ≤ q)
    (ha : Anchor ν S p T q u h.pos) : IsNondegenerate P := by
  obtain ⟨r, hr, c, hc, hl⟩ := ha
  have ht := h.strict.tendsto_atTop
  have hn : Tendsto (fun j => (u j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp ht
  refine (lower_of_axial (z := fun _ => probeUnit ν S p) (y := fun i => ⌊r * (u i : ℝ)⌋₊)
    hS (vanishing_reciprocal h.strict h.pos) h.heated (eventually_input hT hq ht)
    (half_pos hr) hc ?_ hl).nondegenerate
  simpa only [reciprocal, ← div_eq_inv_mul, Function.comp_apply] using
    ((tendsto_nat_floor_mul_div_atTop hr.le).comp hn).eventually_const_le (half_lt_self hr)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat
