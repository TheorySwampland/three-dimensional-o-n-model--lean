module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Regular.Proxy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Integral.Envelope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Envelope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cell
import Mathlib.MeasureTheory.Integral.Prod

/-! # A two-cell integral controlling a magnetic window at its own physical scale -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Critical.Interaction Scaling Filter
open scoped Topology

open MeasureTheory NonGaussian

open QFTInfra.Foundation (Point)
open StatisticalMechanics.PhaseDiagram
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)
namespace SmallWindow

abbrev Pair := Point 2 × Point 2

/-- A fixed observation box containing all cells after rescaling by the window radius. -/
def domain (R : ℝ) : Set Pair :=
  Metric.closedBall (0 : Point 2) (R + 1) ×ˢ Metric.closedBall (0 : Point 2) (R + 1)

theorem domain_compact (R : ℝ) : IsCompact (domain R) :=
  (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)

/-- Pair of half-open cells in coordinates relative to `x`. -/
def block (b : Spacing) (x : Site) (i : Site × Site) : Set Pair :=
  Critical.cell b (i.1 - x) ×ˢ Critical.cell b (i.2 - x)

variable {b : Spacing} {x : Site} {R : ℝ} {Y : Finset Site}

theorem block_measurable (b : Spacing) (x : Site) (i : Site × Site) :
    MeasurableSet (block b x i) :=
  ((measurableSet_singleton _).preimage (measurable_translationSite b)).prod
    ((measurableSet_singleton _).preimage (measurable_translationSite b))

theorem block_volume (b : Spacing) (x : Site) (i : Site × Site) :
    volume.real (block b x i) = (b.val ^ 3) ^ 2 := by
  rw [block, Measure.real_def, Measure.volume_eq_prod, Measure.prod_prod, ENNReal.toReal_mul,
    volume_cell, volume_cell, sq]

theorem cell_bound (hb : b.val ≤ 1) {i : Site} (hi : b.val * ‖i‖ ≤ R) :
    Critical.cell b i ⊆ Metric.closedBall (0 : Point 2) (R + 1) := by
  intro v hv
  change Collision.cell b v = i at hv
  have h := Collision.rounded_dist b v
  rw [Collision.rounded, hv] at h
  rw [Metric.mem_closedBall, dist_zero_right]
  refine (norm_le_norm_sub_add v (latticePoint b.val i)).trans ?_
  rw [norm_sample_site, ← dist_eq_norm, dist_comm, add_comm R]
  exact add_le_add (h.trans hb) hi

theorem block_subset (hb : b.val ≤ 1) (hy : ∀ i ∈ Y, b.val * ‖i - x‖ ≤ R)
    (i : Site × Site) (hi : i ∈ Y ×ˢ Y) : block b x i ⊆ domain R := by
  obtain ⟨hi, hj⟩ := Finset.mem_product.mp hi
  exact Set.prod_mono (cell_bound hb (hy _ hi)) (cell_bound hb (hy _ hj))

theorem block_disjoint (b : Spacing) (x : Site) (Y : Finset Site) :
    ((Y ×ˢ Y : Finset (Site × Site)) : Set (Site × Site)).PairwiseDisjoint (block b x) := by
  intro i _ j _ hij
  apply Set.disjoint_left.mpr
  intro v hi hj
  change Collision.cell b v.1 = i.1 - x ∧ Collision.cell b v.2 = i.2 - x at hi
  change Collision.cell b v.1 = j.1 - x ∧ Collision.cell b v.2 = j.2 - x at hj
  exact hij (Prod.ext (sub_left_inj.mp (hi.1.symm.trans hj.1))
    (sub_left_inj.mp (hi.2.symm.trans hj.2)))

/-- A cellwise inequality summed over a finite pair of windows. No
regularity or geometric shape of the selected set of sites is required. -/
theorem pair_bound (hb : b.val ≤ 1) (hy : ∀ i ∈ Y, b.val * ‖i - x‖ ≤ R)
    (f : Site → Site → ℝ) {B : Pair → ℝ} (hi : IntegrableOn B (domain R))
    (hn : ∀ p, 0 ≤ B p)
    (he : ∀ i ∈ Y, ∀ j ∈ Y, ∀ᵐ p ∂volume.restrict (block b x (i, j)), f i j ≤ B p) :
    (b.val ^ 3) ^ 2 * (∑ i ∈ Y, ∑ j ∈ Y, f i j) ≤ ∫ p in domain R, B p := by
  let U := ⋃ i ∈ Y ×ˢ Y, block b x i
  have hu : U ⊆ domain R := Set.iUnion₂_subset fun i hi => block_subset hb hy i hi
  have hc (i) (h : i ∈ Y ×ˢ Y) := hi.mono_set (block_subset hb hy i h)
  have hs : (∫ p in U, B p) ≤ ∫ p in domain R, B p :=
    setIntegral_mono_set hi (.of_forall hn) (.of_forall fun _ => @hu _)
  refine le_trans ?_ hs
  unfold U
  rw [integral_biUnion_finset _ (fun i _ => block_measurable b x i) (block_disjoint b x Y) hc,
    Finset.sum_product, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  have hm := block_subset hb hy (i, j) (Finset.mem_product.mpr ⟨hi, hj⟩)
  have hv := (measure_mono (μ := volume) hm).trans_lt (domain_compact R).measure_lt_top
  have hle := integral_mono_ae (integrableOn_const hv.ne)
    (hc (i, j) (Finset.mem_product.mpr ⟨hi, hj⟩)) (he i hi j hj)
  simpa only [setIntegral_const, block_volume, smul_eq_mul] using hle

end SmallWindow

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
