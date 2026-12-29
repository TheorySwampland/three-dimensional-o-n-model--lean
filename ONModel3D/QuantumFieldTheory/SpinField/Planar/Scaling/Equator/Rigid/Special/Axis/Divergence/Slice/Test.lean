module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Total.Future.Test.Spin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Total.Future.Test.Real
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Total.Future.Test.Real
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Total.Future.Test.Kernel

/-! The thin slabs centred in a region test every field functional on the
compact tests supported in that region. The spatial width of the slabs
may be required to be small. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Slice

open Critical Filter MeasureTheory QFTInfra.Foundation QFTInfra.WightmanAxiom
open Critical.Rotation (Plane)
open MagneticNet
open SCV (translateSchwartz)
open scoped Topology

/-- The spatial chart position of a point. -/
@[expose] noncomputable def spot (x : Point 2) : Plane := Transfer.swap (Reading.event x).2

private theorem complex_zero {f : SchwartzMap (Point 2) ℂ} (hfc : HasCompactSupport ⇑f)
    (L : SchwartzMap (Point 2) ℂ →L[ℂ] ℂ) (k₀ : ℕ)
    (h : ∀ k, k₀ ≤ k → ∀ x ∈ tsupport ⇑f,
      Tendsto (fun n => L (JointField.complexify (independentSlab n k (x 0) (spot x)))) atTop (𝓝 0))
    (hb : ∀ k, k₀ ≤ k → ∃ B : ℝ, ∀ (n : ℕ), ∀ x ∈ tsupport ⇑f,
      ‖L (JointField.complexify (independentSlab n k (x 0) (spot x)))‖ ≤ B) : L f = 0 := by
  let F (k n : ℕ) (x : Point 2) :=
    L (translateSchwartz (-x) (JointField.complexify (mixedKernel n k))) * f x
  have hlim (k : ℕ) (hk : k₀ ≤ k) : Tendsto (fun n => ∫ x, F k n x) atTop (𝓝 0) := by
    obtain ⟨B,hB⟩ := hb k hk
    have hf₀ : Integrable (⇑f) volume := f.continuous.integrable_of_hasCompactSupport hfc
    have hi : Tendsto (fun n => ∫ x, F k n x) atTop (𝓝 (∫ _ : Point 2, (0 : ℂ))) := by
      refine tendsto_integral_of_dominated_convergence (fun x => B * ‖f x‖) (fun n => ?_)
        (hf₀.norm.const_mul B) (fun n => .of_forall fun x => ?_) (.of_forall fun x => ?_)
      · have he := (OSReconstruction.continuous_translateSchwartz_unrestricted
          (JointField.complexify (mixedKernel n k))).comp continuous_neg
        exact ((L.continuous.comp he).mul f.continuous).aestronglyMeasurable
      · by_cases hz : f x = 0
        · simp [F,hz]
        dsimp only [F]
        rw [norm_mul,mixedKernel_translate]
        exact mul_le_mul_of_nonneg_right (hB n x (subset_tsupport _ hz)) (norm_nonneg _)
      · by_cases hz : f x = 0
        · simp [F,hz]
        simpa only [F,mixedKernel_translate,zero_mul,spot] using
          (h k hk x (subset_tsupport _ hz)).mul_const (f x)
    simpa only [integral_zero] using hi
  have hsmall (k : ℕ) : ∃ n : ℕ, k ≤ n ∧ (k₀ ≤ k → ‖∫ x, F k n x‖ < 1 / ((k : ℝ) + 1)) := by
    by_cases hk : k₀ ≤ k
    · have hr : 0 < (1 / ((k : ℝ) + 1)) := by positivity
      have ht := (hlim k hk).norm
      rw [norm_zero] at ht
      obtain ⟨n,hn⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds hr))
      exact ⟨max n k,le_max_right _ _,fun _ => hn _ (le_max_left _ _)⟩
    · exact ⟨k,le_rfl,fun h => absurd h hk⟩
  choose N hN hsmallN using hsmall
  have hzero : Tendsto (fun k => ∫ x, F k (N k) x) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [eventually_ge_atTop k₀] with k hk
    exact (hsmallN k hk).le
  exact tendsto_nhds_unique ((mixedIdentity N hN).tendsto_integral_apply_translate_test_mul f hfc L) hzero

private theorem real_zero {f : RealTest} (hfc : HasCompactSupport ⇑f) (L : RealTest →L[ℝ] ℂ) (k₀ : ℕ)
    (h : ∀ k, k₀ ≤ k → ∀ x ∈ tsupport ⇑f,
      Tendsto (fun n => L (independentSlab n k (x 0) (spot x))) atTop (𝓝 0))
    (hb : ∀ k, k₀ ≤ k → ∃ B : ℝ, ∀ (n : ℕ), ∀ x ∈ tsupport ⇑f,
      ‖L (independentSlab n k (x 0) (spot x))‖ ≤ B) : L f = 0 := by
  have hs : tsupport ⇑(JointField.complexify f) = tsupport ⇑f := by
    unfold tsupport
    congr 1
    ext x
    change ((f x : ℂ) ≠ 0) ↔ f x ≠ 0
    simp
  rw [← MagneticNet.complexifyFunctional_apply L f]
  refine complex_zero (compact_complexify f hfc) (MagneticNet.complexifyFunctional L) k₀ ?_ ?_
  · simpa only [MagneticNet.complexifyFunctional_apply,hs] using h
  · simpa only [MagneticNet.complexifyFunctional_apply,hs] using hb

theorem local_zero (L : SpinTest 2 →L[ℝ] ℂ) (k₀ : ℕ) {f : SpinTest 2} (hfc : HasCompactSupport ⇑f)
    (h : ∀ (i : Fin 2) (k : ℕ), k₀ ≤ k → ∀ x ∈ tsupport ⇑f,
      Tendsto (fun n => L (componentTest i (independentSlab n k (x 0) (spot x)))) atTop (𝓝 0))
    (hb : ∀ (i : Fin 2) (k : ℕ), k₀ ≤ k → ∃ B : ℝ, ∀ (n : ℕ), ∀ x ∈ tsupport ⇑f,
      ‖L (componentTest i (independentSlab n k (x 0) (spot x)))‖ ≤ B) : L f = 0 := by
  rw [← sum_component_project f,map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hs := tsupport_projectTest_subset i f
  let P : RealTest →L[ℝ] SpinTest 2 := SchwartzMap.postcompCLM
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single i (1 : ℝ)))
  exact real_zero (f := projectTest i f) (hasCompactSupport_projectTest hfc i) (L.comp P) k₀
    (fun k hk x hx => h i k hk x (hs hx))
    (fun k hk => (hb i k hk).imp fun B hB n x hx => hB n x (hs hx))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Slice
