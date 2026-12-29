module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Fit
import Mathlib.Topology.MetricSpace.Thickening

/-! The fixed lattice of a compact inner window fits into the moving lattice of an open window. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Contact

open Filter Metric Real Set
open UniqueCFT.Entropy.Sweep
open scoped Topology

variable {t : ℕ → ℝ} {ω : ℕ → Circle × ℂ} {U : Ultrafilter ℕ} {a : Circle}

private theorem position_fixed (j : UniqueCFT.Entropy.Sweep.Site) : position (1,0) j = embed j := by
  simp [position]

theorem position_gap (p : Circle × ℂ) (i j : UniqueCFT.Entropy.Sweep.Site) :
    ‖position (1,0) i - position (1,0) j‖ = ‖position p i - position p j‖ := by
  rw [position_fixed,position_fixed,position,position,← (rotation p.1).map_sub,
    add_sub_add_right_eq_sub,LinearIsometryEquiv.norm_map]

theorem rotated_window (a : Circle) {D : Set ℂ} (hD : Window D) :
    Window (rotation a ⁻¹' D) := by
  refine ⟨hD.measurable.preimage (rotation a).continuous.measurable,?_⟩
  obtain ⟨R,hR⟩ := hD.bounded.exists_norm_le
  refine isBounded_iff_forall_norm_le.mpr ⟨R,fun z hz => ?_⟩
  rw [← (rotation a).norm_map z]
  exact hR _ hz

/-- At every sufficiently fine mesh, the lattice points sampled in the
fixed rotated-back inner window are also sampled by the moving outer window. -/
theorem test_fixed_subset {D A : Set ℂ} (ht : Tendsto t U atTop)
    (hω : ∀ i, (ω i).2 ∈ cell) (ha : Tendsto (fun i => (ω i).1) U (𝓝 a))
    (hD : Window D) (hA : IsOpen A) (hAw : Window A) (hDA : closure D ⊆ A) :
    ∀ᶠ i in U, ∀ n, test t (fun _ => (1,0)) (rotation a ⁻¹' D) i n ⊆ test t ω A i n := by
  let N (i : ℕ) := exp (t i)
  let θ (i : ℕ) := ‖((ω i).1 : ℂ) - (a : ℂ)‖
  have hN (i : ℕ) : 0 < N i := exp_pos _
  have htop := tendsto_exp_atTop.comp ht
  have hθ : Tendsto θ U (𝓝 0) := by
    have hc : Continuous (fun b : Circle => (b : ℂ)) := continuous_subtypeVal
    simpa only [θ,Function.comp_apply,sub_self,norm_zero] using
      (((hc.tendsto a).comp ha).sub_const (a : ℂ)).norm
  obtain ⟨R,hR⟩ := hD.bounded.exists_norm_le
  obtain ⟨δ,hδ,hcollar⟩ := hD.bounded.isCompact_closure.exists_cthickening_subset_open hA hDA
  have hsmall : Tendsto (fun i => (N i)⁻¹ * 2 + θ i * R) U (𝓝 0) := by
    simpa only [N,Function.comp_apply,zero_mul,add_zero] using
      ((tendsto_inv_atTop_zero.comp htop).mul_const (2 : ℝ)).add (hθ.mul_const R)
  filter_upwards [hsmall.eventually_lt_const hδ] with i hi n j hj
  change j ∈ sites (1,0) (magnify (N i) (rotation a ⁻¹' D)) at hj
  change j ∈ sites (ω i) (magnify (N i) A)
  obtain ⟨x,hx,hxe⟩ := (mem_sites ((rotated_window a hD).magnify (hN i)).bounded).mp hj
  let u := (N i)⁻¹ • embed j
  let v := (N i)⁻¹ • position (ω i) j
  have hxu : x = u := by
    dsimp only [u]
    rw [← position_fixed j,← hxe,inv_smul_smul₀ (hN i).ne']
  have hDu : rotation a u ∈ D := hxu ▸ hx
  have hu : ‖u‖ ≤ R := by
    rw [← (rotation a).norm_map u]
    exact hR _ hDu
  have hdisp : dist v (rotation (ω i).1 u) ≤ (N i)⁻¹ * 2 := by
    dsimp only [u,v]
    rw [position,← map_smul,LinearIsometryEquiv.dist_map,dist_eq_norm,← smul_sub,
      add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (hN i).le)]
    exact mul_le_mul_of_nonneg_left (norm_le_two_of_mem_cell (hω i)) (inv_nonneg.mpr (hN i).le)
  have hrot : dist (rotation (ω i).1 u) (rotation a u) ≤ θ i * R := by
    rw [dist_eq_norm,rotation_apply,rotation_apply,← sub_mul,norm_mul]
    exact mul_le_mul_of_nonneg_left hu (norm_nonneg _)
  apply (mem_sites (hAw.magnify (hN i)).bounded).mpr
  refine ⟨v,hcollar ?_,smul_inv_smul₀ (hN i).ne' _⟩
  apply thickening_subset_cthickening δ (closure D)
  exact mem_thickening_iff.mpr ⟨rotation a u,subset_closure hDu,
    ((dist_triangle _ (rotation (ω i).1 u) _).trans (add_le_add hdisp hrot)).trans_lt hi⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Contact
end
