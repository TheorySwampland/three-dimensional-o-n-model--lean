module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cell
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ReadingRadius

/-! Assign each lattice displacement the exact mass of its half-open
cell under the window centered at x. The finite sum is a probability
average at every sufficiently small spacing. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split

open MeasureTheory QFTInfra.Foundation
open Critical (Spacing RealTest norm_sample_site mem_box_norm)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint IsUnitBumpAt)

theorem grid_average {p : RealTest} {x : Point 2} {r : ℝ} (hp : IsUnitBumpAt p x r)
    (a : Spacing) (ha : a.val ≤ r) :
    ∃ (n : ℕ) (c : Fin n → ℝ) (w : Fin n → Point 2), (∀ i, 0 ≤ c i) ∧
      (∑ i, c i) = 1 ∧ (∀ i, OnGrid (w i) ∧ ‖w i‖ ≤ 2*r) ∧
      ∀ F : Point 2 → ℝ, Integrable (fun v => p v * F (rounded a (v-x))) ∧
        (∑ i, c i * F (w i)) = ∫ v, p v * F (rounded a (v-x)) := by
  classical
  let S := (box ⌈2*r / a.val⌉₊).filter fun z => ‖latticePoint a.val z‖ ≤ 2*r
  let k (v : Point 2) := cell a (v-x)
  have hm : Measurable k := (measurable_cell a).comp (measurable_id.sub_const x)
  have hk (v : Point 2) (hv : p v ≠ 0) : k v ∈ S := by
    have hl : ‖latticePoint a.val (k v)‖ ≤ 2*r := by
      have he := norm_le_norm_sub_add (rounded a (v-x)) (v-x)
      have hd := rounded_dist a (v-x)
      have hx : dist v x ≤ r := Metric.mem_closedBall.mp (hp.support hv)
      rw [dist_eq_norm] at hd hx
      change ‖rounded a (v-x)‖ ≤ 2*r
      linarith only [he,hd,hx,ha]
    refine Finset.mem_filter.mpr ⟨mem_box_norm.mpr ?_,hl⟩
    rw [norm_sample_site] at hl
    exact ((le_div_iff₀' a.property).mpr hl).trans (Nat.le_ceil _)
  let W (z : Site) := (k ⁻¹' {z}).indicator (⇑p)
  let m (z : Site) := ∫ v, W z v
  have hi (z : Site) : Integrable (W z) :=
    (p.continuous.integrable_of_hasCompactSupport hp.hasCompactSupport).indicator
      ((measurableSet_singleton z).preimage hm)
  have hn (z : Site) : 0 ≤ m z := integral_nonneg (Set.indicator_nonneg fun v _ => hp.nonneg v)
  have hsum (F : Point 2 → ℝ) : Integrable (fun v => p v * F (rounded a (v-x))) ∧
      (∑ z ∈ S, m z * F (latticePoint a.val z)) = ∫ v, p v * F (rounded a (v-x)) := by
    have he : (fun v => p v * F (rounded a (v-x))) =
        (fun v => ∑ z ∈ S, W z v * F (latticePoint a.val z)) := by
      funext v
      simp only [W, Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff,
        ite_mul, zero_mul, Finset.sum_ite_eq]
      by_cases h : p v = 0
      · simp [h]
      · rw [ite_eq_left (hk v h)]
        rfl
    rw [he]
    refine ⟨integrable_finsetSum _ fun z _ => (hi z).mul_const _, ?_⟩
    rw [integral_finsetSum _ fun z _ => (hi z).mul_const _]
    exact Finset.sum_congr rfl fun z _ => (integral_mul_const _ (W z)).symm
  let e := (Fintype.equivFin ↥S).symm
  have he (G : Site → ℝ) : ∑ i, G (e i).val = ∑ z ∈ S, G z := by
    refine (e.sum_comp (fun z : ↥S => G z.val)).trans ?_
    simpa only [Finset.attach_eq_univ] using Finset.sum_attach S G
  refine ⟨_, fun i => m (e i).val, fun i => latticePoint a.val (e i).val, fun _ => hn _,
    (he m).trans ?_, fun i => ⟨⟨a, (e i).val, rfl⟩, (Finset.mem_filter.mp (e i).property).2⟩,
    fun F => ⟨(hsum F).1, (he (fun z => m z * F (latticePoint a.val z))).trans (hsum F).2⟩⟩
  simpa only [mul_one, hp.mass] using (hsum (fun _ => 1)).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split
