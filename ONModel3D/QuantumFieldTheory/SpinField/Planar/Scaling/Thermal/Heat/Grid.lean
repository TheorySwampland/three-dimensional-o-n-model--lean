module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cell

/-! A heat bond is spread uniformly over the cell of its initial vertex.
The cell mass cancels when integrating, while at a fixed point the factor
is the reciprocal of the thermal bond unit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Lattice

open Filter MeasureTheory Set StatisticalMechanics StatisticalMechanics.PhaseDiagram XY
open Critical (Spacing)
open QFTInfra.Foundation
open NonGaussian.Bridge.Arm (readCharge)

variable (p : Charge Site) (β d : ℝ)

/-- Response of one outgoing heat bond, including the speed of heating. -/
def single (e : LatticeBond) (u : ℝ) : ℝ :=
  d * mark (readCharge (freeState (β - u*d))) p
    (evaluation e.1 / evaluation (target e))

theorem response_sum (B : Finset LatticeBond) (u : ℝ) :
    response B p β d u = ∑ e ∈ B, single p β d e u := by
  rw [Finset.sum_subtype B (fun _ => Iff.rfl)]
  rfl

theorem single_eq (e : LatticeBond) : single p β d e = response {e} p β d := by
  funext u
  rw [response_sum, Finset.sum_singleton]

/-- A thermal density at one physical point, with one term for each of
the three lattice directions. -/
def density (a : Spacing) (u : ℝ) (z : Point 2) : ℝ :=
  ∑ i : Fin 3, single p β d (Collision.cell a z, i) u * (a.val ^ 3)⁻¹

def spatial (a : Spacing) (x : Site) : Point 2 → ℝ :=
  (Critical.cell a x).indicator fun _ => (a.val ^ 3)⁻¹

private theorem cell_measurable (a : Spacing) (x : Site) : MeasurableSet (Critical.cell a x) :=
  (measurableSet_singleton x).preimage (Critical.measurable_translationSite a)

private theorem spatial_integrable (a : Spacing) (x : Site) : Integrable (spatial a x) := by
  have hp : 0 < (volume (Critical.cell a x)).toReal := by
    rw [Critical.volume_cell]
    exact pow_pos a.property _
  exact (integrableOn_const (ENNReal.toReal_pos_iff.mp hp).2.ne).integrable_indicator
    (cell_measurable a x)

private theorem spatial_mass (a : Spacing) (x : Site) : (∫ z, spatial a x z) = 1 := by
  rw [spatial, integral_indicator (cell_measurable a x), setIntegral_const,
    Measure.real_def, Critical.volume_cell, smul_eq_mul, mul_inv_cancel₀ (pow_pos a.property _).ne']

def piece (a : Spacing) (s : ℝ) (e : LatticeBond) (v : ℝ × Point 2) : ℝ :=
  (Ioc 0 s).indicator (single p β d e) v.1 * spatial a e.1 v.2

/-- The space-time density for all outgoing edges in a finite set of cells. -/
def grid (a : Spacing) (s : ℝ) (B : Finset Site) (v : ℝ × Point 2) : ℝ :=
  ∑ e ∈ B ×ˢ (Finset.univ : Finset (Fin 3)), piece p β d a s e v

theorem grid_eq {a : Spacing} {s u : ℝ} {B : Finset Site} {z : Point 2}
    (hu : u ∈ Ioc 0 s) (hz : Collision.cell a z ∈ B) :
    grid p β d a s B (u,z) = density p β d a u z := by
  rw [grid, Finset.sum_product, Finset.sum_eq_single_of_mem _ hz]
  · have hx : z ∈ Critical.cell a (Collision.cell a z) := rfl
    simp only [density, piece, spatial, indicator_of_mem hu, indicator_of_mem hx]
  intro x _ hx
  have hn : z ∉ Critical.cell a x := fun h => hx (Eq.symm (show Collision.cell a z = x from h))
  simp only [piece, spatial, indicator_of_notMem hn, mul_zero, Finset.sum_const_zero]

theorem grid_zero {a : Spacing} {s u : ℝ} {B : Finset Site} {z : Point 2}
    (hu : u ∉ Ioc 0 s) : grid p β d a s B (u,z) = 0 := by
  simp only [grid, piece, indicator_of_notMem hu, zero_mul, Finset.sum_const_zero]

variable {β d : ℝ} (a : Spacing) {s : ℝ}

private theorem piece_integrable (hd : 0 ≤ d) (ha : s*d ≤ β) (e : LatticeBond) :
    Integrable (piece p β d a s e) := by
  have hi := (integrable {e} p hd ha).integrable_indicator measurableSet_Ioc
  unfold piece
  rw [single_eq, Measure.volume_eq_prod]
  exact hi.mul_prod (spatial_integrable a e.1)

theorem grid_integrable (B : Finset Site) (hd : 0 ≤ d) (ha : s*d ≤ β) :
    Integrable (grid p β d a s B) :=
  integrable_finsetSum _ fun e _ => piece_integrable p a hd ha e

theorem grid_nonneg (B : Finset Site) (hd : 0 ≤ d) (ha : s*d ≤ β) (v : ℝ × Point 2) :
    0 ≤ grid p β d a s B v := by
  refine Finset.sum_nonneg fun e _ => mul_nonneg ?_ ?_
  · rw [single_eq]
    by_cases hu : v.1 ∈ Ioc 0 s
    · rw [indicator_of_mem hu]
      exact nonneg _ _ hd (sub_nonneg.mpr ((mul_le_mul_of_nonneg_right hu.2 hd).trans ha))
    · rw [indicator_of_notMem hu]
  · exact indicator_nonneg (fun _ _ => inv_nonneg.mpr (pow_pos a.property 3).le) _

/-- The cell integral costs exactly the retained lattice sum. -/
theorem grid_bound (B : Finset Site) (hs : 0 ≤ s) (hd : 0 ≤ d) (ha : s*d ≤ β) :
    (∫ v, grid p β d a s B v) ≤
      readCharge (freeState β) p - readCharge (freeState (β - s*d)) p := by
  refine le_trans ?_ (retained (B ×ˢ Finset.univ) p hs hd ha)
  unfold grid
  rw [integral_finsetSum _ (fun e _ => piece_integrable p a hd ha e),
    intervalIntegral.integral_of_le hs]
  simp only [response_sum]
  have hi (e : LatticeBond) : IntegrableOn (single p β d e) (Ioc 0 s) := by
    rw [single_eq]
    exact integrable _ _ hd ha
  rw [integral_finsetSum _ (fun e _ => hi e)]
  refine le_of_eq (Finset.sum_congr rfl fun e _ => ?_)
  unfold piece
  rw [Measure.volume_eq_prod, integral_prod_mul, spatial_mass,
    mul_one, integral_indicator measurableSet_Ioc]

/-- The cutoff is only for the finite lattice inequality. At each fixed
physical point the corresponding lattice cell is eventually retained. -/
def cutoff (a : ℕ → Spacing) (n : ℕ) : Finset Site :=
  box ⌈(n : ℝ) / (a n).val⌉₊

theorem eventually_cutoff (a : ℕ → Spacing) (z : Point 2) :
    ∀ᶠ n in atTop, Collision.cell (a n) z ∈ cutoff a n := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop ‖z‖] with n hn
  rw [cutoff, box, Fintype.mem_piFinset]
  intro i
  have h := (norm_le_pi_norm z i).trans hn
  rw [Real.norm_eq_abs] at h
  have hb := Nat.le_ceil ((n : ℝ) / (a n).val)
  have hc := (div_le_div_of_nonneg_right h (a n).property.le).trans hb
  have hc' : |z i / (a n).val| ≤ (⌈(n : ℝ) / (a n).val⌉₊ : ℝ) := by
    rwa [abs_div, abs_of_nonneg (a n).property.le]
  rw [Finset.mem_Icc, Collision.cell]
  constructor
  · exact Int.le_floor.mpr (by push_cast; exact (abs_le.mp hc').1)
  · exact_mod_cast (Int.floor_le _).trans (abs_le.mp hc').2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Lattice
