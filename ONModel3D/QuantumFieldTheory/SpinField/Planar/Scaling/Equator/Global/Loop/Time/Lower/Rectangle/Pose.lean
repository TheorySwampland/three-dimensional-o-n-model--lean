module

public import UniqueCFT.Entropy.Contact.Region
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A common limiting angle localizes the selected placements on the
undisplaced physical lattice. The cell phases vanish at the mesh scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Rectangle

open Filter Set Metric Bornology
open UniqueCFT.Entropy.Sweep
open scoped Topology

theorem pose_limit (ω : ℕ → Circle × ℂ) (U : Ultrafilter ℕ) :
    ∃ a : Circle, Tendsto (fun i => (ω i).1) U (𝓝 a) := by
  obtain ⟨a,_,ha⟩ := isCompact_univ.ultrafilter_le_nhds'
    (U.map fun i => (ω i).1) (Eventually.of_forall fun b : Circle => mem_univ b)
  exact ⟨a,ha⟩

theorem pose_closed {l : Filter ℕ} {N : ℕ → ℝ} {ω : ℕ → Circle × ℂ} {a : Circle}
    (hN : Tendsto N l atTop) (hω : ∀ i, (ω i).2 ∈ cell)
    (ha : Tendsto (fun i => (ω i).1) l (𝓝 a))
    {A B : Set ℂ} (hA : Window A) (hB : IsOpen B) (hAB : closure A ⊆ B) :
    ∃ K : Set ℂ, IsClosed K ∧ K ⊆ B ∧
      ∀ᶠ i in l, ∀ j ∈ sites (ω i) (magnify (N i) A),
        (N i)⁻¹ • embed j ∈ rotation a ⁻¹' K := by
  obtain ⟨δ,hδ,hthick⟩ := hA.bounded.isCompact_closure.exists_cthickening_subset_open hB hAB
  obtain ⟨K,hK⟩ := hA.bounded.exists_norm_le
  refine ⟨cthickening δ (closure A),isClosed_cthickening, hthick,?_⟩
  let R := max K 0 + 1
  have hR : 0 < R := add_pos_of_nonneg_of_pos (le_max_right _ _) zero_lt_one
  have hlim : Tendsto (fun i => ‖(a : ℂ) - ((ω i).1 : ℂ)‖) l (𝓝 0) := by
    have hc : Continuous (fun b : Circle => (b : ℂ)) := continuous_subtypeVal
    simpa only [Function.comp_apply,sub_self,norm_zero] using (((hc.tendsto a).comp ha).const_sub (a : ℂ)).norm
  have hdN := (tendsto_const_nhds (x := (2:ℝ))).div_atTop hN
  filter_upwards [hN.eventually_gt_atTop 0, hdN.eventually_lt_const (half_pos hδ),
    hdN.eventually_lt_const zero_lt_one,
    hlim.eventually_lt_const (div_pos (half_pos hδ) hR)] with i hi hiδ hi₁ hiangle
  intro j hj
  obtain ⟨z,hz,hz'⟩ := (mem_sites (hA.magnify hi).bounded).mp hj
  let u := (N i)⁻¹ • embed j
  have hdisp : dist z (rotation (ω i).1 u) ≤ 2 / N i := by
    have he : z = (N i)⁻¹ • position (ω i) j := by
      rw [← hz', inv_smul_smul₀ hi.ne']
    rw [he, position, ← map_smul, LinearIsometryEquiv.dist_map, dist_eq_norm, ← smul_sub,
      add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hi.le), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (norm_le_two_of_mem_cell (hω i)) (inv_nonneg.mpr hi.le)
  have hu : ‖u‖ ≤ R := by
    have h := dist_triangle (rotation (ω i).1 u) z 0
    rw [dist_zero_right, LinearIsometryEquiv.norm_map, dist_comm _ z, dist_zero_right] at h
    exact h.trans (by
      unfold R
      linarith only [hdisp, hi₁, (hK z hz).trans (le_max_left K 0)])
  have hrot : dist (rotation a u) (rotation (ω i).1 u) < δ/2 := by
    rw [dist_eq_norm, rotation_apply, rotation_apply, ← sub_mul, norm_mul]
    exact (mul_le_mul_of_nonneg_left hu (norm_nonneg _)).trans_lt
      ((lt_div_iff₀ hR).mp hiangle)
  apply thickening_subset_cthickening δ (closure A)
  refine mem_thickening_iff.mpr ⟨z,subset_closure hz,?_⟩
  refine (dist_triangle _ (rotation (ω i).1 u) _).trans_lt ?_
  rw [dist_comm _ z]
  linarith only [hrot,hdisp,hiδ]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Rectangle
end
