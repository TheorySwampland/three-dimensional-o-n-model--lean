module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Coordinates
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Riemann
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Factor

/-! Only one extra lattice site is summed on a translation shell.
Reduce its positive volume normalization to the existing joint
lattice Riemann theorem and allow a moving kernel on the compact
support of the scalar weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Parallel.Cubature

open Filter MeasureTheory QFTInfra.Foundation
open scoped Topology
open Stress.Fixed.Construction.Response (mesh mesh_val mesh_vanishing)
open Stress.Fixed.Construction.ContactGrid (tendsto_sample)

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {R : ℝ} {f G : Point 2 → ℝ}
    {X : ι → Site → ℝ}

def nodes (R : ℝ) (n : ℕ) := box ⌈R*n⌉₊

def cell (n : ℕ) := (n:ℝ)⁻¹^3

def sum (R : ℝ) (n : ℕ) (f : Point 2 → ℝ) :=
  ∑ b ∈ nodes R n, cell n * f (scale n b)

theorem contains {n : ℕ} (hn : 0 < n) {b : Site} (hb : ‖scale n b‖ ≤ R) :
    b ∈ nodes R n := by
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  apply Critical.mem_box_norm.mpr
  apply (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).mpr
  intro j
  have hi := (norm_le_pi_norm (scale n b) j).trans hb
  rw [scale,Real.norm_eq_abs,abs_div,abs_of_pos hp,div_le_iff₀ hp] at hi
  rw [Int.norm_eq_abs]
  exact hi.trans (Nat.le_ceil _)

theorem volume_limit (hc : Continuous f) (hk : HasCompactSupport f)
    (hr : ∀ x ∈ tsupport f, ‖x‖ ≤ R) :
    Tendsto (fun n => sum R n f) atTop (𝓝 (∫ x, f x)) := by
  let g : (Fin 1 → Point 2) → ℝ := fun y => f (y 0)
  have hg : HasCompactSupport g := by
    have hK := isCompact_pi_infinite (s := fun _ : Fin 1 => tsupport f) (fun _ => hk.isCompact)
    refine hK.of_isClosed_subset (isClosed_tsupport _) (closure_minimal ?_ hK.isClosed)
    intro y hy i
    fin_cases i
    exact subset_tsupport _ hy
  have ht := tendsto_sample mesh_vanishing (hc.comp (continuous_apply 0)) hg
  have he : (∫ y, g y) = ∫ x, f x :=
    (volume_preserving_funUnique (Fin 1) (Point 2)).integral_comp' f
  change Tendsto (fun n => ∑' b : Fin 1 → Site,
    (mesh n).val ^ (3*1) * g (Stress.position (mesh n) ∘ b)) atTop (𝓝 (∫ y, g y)) at ht
  rw [he] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hz (b : Site) : Stress.position (mesh n) b = scale n b := by
    funext j
    rw [Stress.position,mesh_val hn,scale,div_eq_mul_inv,mul_comm]
  rw [← (Equiv.funUnique (Fin 1) Site).symm.tsum_eq]
  change (∑' b : Site, (mesh n).val^3 * f (Stress.position (mesh n) b)) = _
  simp_rw [hz,mesh_val hn]
  refine tsum_eq_sum (s := nodes R n) (fun b hb => ?_)
  rw [image_eq_zero_of_notMem_tsupport (fun hh => hb (contains hn (hr _ hh))),mul_zero]

def weighted (R : ℝ) (n : ℕ) (f : Point 2 → ℝ) (T : Site → ℝ) :=
  ∑ b ∈ nodes R n, cell n * (f (scale n b) * T b)

theorem weighted_limit (hn : Tendsto N l atTop) (hc : Continuous f)
    (hk : HasCompactSupport f) (hr : ∀ x ∈ tsupport f, ‖x‖ ≤ R)
    (hg : ∀ x ∈ tsupport f, ContinuousAt G x)
    (hx : ∀ δ > (0:ℝ), ∀ᶠ i in l, ∀ b, scale (N i) b ∈ tsupport f →
      |X i b - G (scale (N i) b)| < δ) :
    Tendsto (fun i => weighted R (N i) f (X i)) l (𝓝 (∫ x, f x * G x)) := by
  have hf : Continuous (fun x => f x * G x) := by
    refine continuous_of_tsupport fun x hx' => hc.continuousAt.mul ?_
    exact hg _ (tsupport_mul_subset_left hx')
  have hw := (volume_limit hf (hk.mul_right (f' := G))
    (fun x hx' => hr x (tsupport_mul_subset_left hx'))).comp hn
  have ha : tsupport (fun x => |f x|) ⊆ tsupport f := by
    apply closure_mono
    intro x hx' hx
    apply hx'
    simp [show f x = 0 from hx]
  have hm := volume_limit hc.abs hk.abs (fun x hx' => hr x (ha hx'))
  obtain ⟨M,hM⟩ := hm.bddAbove_range
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  let δ := (ε/2)/(|M|+1)
  have hd : 0 < δ := by unfold δ; positivity
  filter_upwards [hx δ hd,Metric.tendsto_nhds.mp hw _ (half_pos he)] with i hi hj
  refine lt_of_le_of_lt (dist_triangle _ _ _) ((add_lt_add_of_le_of_lt ?_ hj).trans_eq
    (add_halves ε))
  rw [Real.dist_eq]
  change |weighted R (N i) f (X i) - sum R (N i) (fun x => f x * G x)| ≤ ε/2
  rw [weighted,sum,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ sum R (N i) (fun x => |f x|) * δ := by
      rw [sum,Finset.sum_mul]
      refine Finset.sum_le_sum fun b _ => ?_
      rw [← mul_sub,← mul_sub,abs_mul,abs_of_nonneg (by unfold cell; positivity : 0 ≤ cell (N i)),
        abs_mul,mul_assoc]
      by_cases hb : scale (N i) b ∈ tsupport f
      · exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hi b hb).le (abs_nonneg _)) (by unfold cell; positivity)
      simp [image_eq_zero_of_notMem_tsupport hb]
    _ ≤ (|M|+1)*δ := mul_le_mul_of_nonneg_right
      ((hM (Set.mem_range_self _)).trans ((le_abs_self _).trans (by linarith))) hd.le
    _ = ε/2 := mul_div_cancel₀ _ (by positivity : |M|+1 ≠ 0)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Parallel.Cubature
end
