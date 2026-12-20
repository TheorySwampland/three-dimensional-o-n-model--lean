module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.BinaryTest
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Flip
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.ClusterBound
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Truncated
import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Mix

/-! The sourced mass off the exterior component is exactly the finite
plus covariance, scalar-variance/finite.md (4). -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Binary

open Filter MeasureTheory
open scoped Topology Classical
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField
open QFTModel.ONModel3D.StatisticalMechanics.Ising (siteProbe)

variable {β : ℝ} {l : ℕ} {x y : Site}

private theorem vol_mean (β : ℝ) (hx : x ∈ box l) :
    readings (vol true β l) (siteProbe x) =
      expectation (bonds l) (term l) (fun _ => β) (atom l x) := by
  rw [vol_monomial true l β _ (atom l x) (fill_atom hx _),strength_true]

theorem clusters_hit_one (hb : 0 ≤ β) (hx : x ∈ box l) (hy : y ∈ box l) :
    (clusters β l x y).real {o | x ∈ component o} =
      readings (vol true β l) (siteProbe x) * readings (vol true β l) (siteProbe y) := by
  have hm := tone_pair β l x y
  simp_rw [tone_mean] at hm
  rw [clusters_tone hb,Finset.sum_filter,vol_mean β hx,vol_mean β hy]
  simp only [Set.mem_ofPred_eq]
  rw [hm,expectation,expectation,div_mul_div_comm,sq,mul_comm (numerator _ _ _ (atom l y))]

theorem clusters_avoid_one (hb : 0 ≤ β) {l : ℕ} {x y : Site}
    (hx : x ∈ box l) (hy : y ∈ box l) :
    (clusters β l x y).real {o | x ∉ component o} = readings (vol true β l) (pair x y) -
      readings (vol true β l) (siteProbe x) * readings (vol true β l) (siteProbe y) := by
  change (clusters β l x y).real {o | x ∈ component o}ᶜ = _
  rw [measureReal_compl (Set.to_countable _).measurableSet,clusters_total hb hx hy,
    clusters_hit_one hb hx hy]

theorem tendsto_clusters_avoid_one (hb : 0 ≤ β) (x : Site) :
    Tendsto (fun l => (clusters β l x 0).real {o | x ∉ component o}) atTop
      (𝓝 (OrderedPhase.truncated (plus β) x)) := by
  have ht (F : Test) :
      Tendsto (fun l => readings (vol true β l) F) atTop (𝓝 (readings (plus β) F)) :=
    tendsto_vol_readings true hb F
  have h := (ht (pair x 0)).sub ((ht (siteProbe x)).mul (ht (siteProbe 0)))
  rw [truncated_formula (plus_stationary hb),plus_mean hb,sq]
  rw [plus_mean hb,plus_mean hb] at h
  refine h.congr' ?_
  filter_upwards [eventually_subset_box {x,0}] with l hl
  exact (clusters_avoid_one hb (hl (by simp)) (hl (by simp))).symm

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Binary
