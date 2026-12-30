module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Latitude.Bound
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Slope.Layer
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The vertical slice of a joint test in the latitude patch.
The derivative of the slice is the vertical Fréchet derivative
in the latitude functional. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Latitude

open Filter Metric Real Set
open Loop (patch)
open UniqueCFT.Entropy.Sweep (magnify)
open UniqueCFT.Entropy.Sweep.ArcLoop (orbit_re orbit_im orbit_norm)
open scoped Topology ComplexConjugate

variable {θ r s t h ε : ℝ} {z w : ℂ}

open Corner.Shape (angle radius)
open UniqueCFT.Entropy.Sweep (direction norm_mul_direction)

variable {q : ℝ}

open Corner (Rotations Polar)
open Corner.Shape (outer)
open Corner.Mix (Admissible)
open UniqueCFT.Entropy.Pulse (planeNet planeNet_monotone)
open UniqueCFT.Modular.Inclusion (Ground)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {x : H} {ξ : ℝ → H} {T c : ℝ} {η : ℝ × ℝ → ℝ}

open Corner.Average (OrderedLayer Window avg)
open MeasureTheory
open UniqueCFT.Entropy.Sweep (orientation)

variable {K B : ℝ} {f : C(Circle, ℝ)}
open Loop (Weight)

theorem test_smooth (hw : Weight η) (θ : ℝ) :
    ContDiff ℝ 1 (fun r => η (θ,r)) :=
  hw.smooth.comp (contDiff_const.prodMk contDiff_id)

theorem test_support (hs : tsupport η ⊆ patch) (θ : ℝ) :
    tsupport (fun r => η (θ,r)) ⊆ widths := by
  have h : tsupport (fun r => η (θ,r)) ⊆ (fun r => (θ,r)) ⁻¹' tsupport η :=
    closure_minimal (fun _ hr => subset_closure hr)
      ((isClosed_tsupport η).preimage (continuous_const.prodMk continuous_id))
  exact fun _ hr => (hs (h hr)).2

theorem test_deriv (hw : Weight η) (θ r : ℝ) :
    deriv (fun t => η (θ,t)) r = fderiv ℝ η (θ,r) (0,1) :=
  ((hw.smooth.differentiable one_ne_zero (θ,r)).hasFDerivAt.comp_hasDerivAt r
    ((hasDerivAt_const r θ).prodMk (hasDerivAt_id' r))).deriv

theorem test_bound (hw : Weight η) : ∃ K : ℝ, 0 < K ∧ ∀ z, |η z| ≤ K := by
  obtain ⟨C,hC⟩ := hw.compact.isCompact.exists_bound_of_continuousOn hw.smooth.continuous.continuousOn
  refine ⟨max C 1,lt_max_of_lt_right one_pos,fun z => ?_⟩
  by_cases hz : z ∈ tsupport η
  · exact le_trans (show |η z| ≤ C from hC z hz) (le_max_left ..)
  rw [image_eq_zero_of_notMem_tsupport hz,abs_zero]
  exact zero_le_one.trans (le_max_right ..)

def radial (G : Ground H) (x : H) (η : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  (2 * sin z.1 * Corner.disk G x z.2) * fderiv ℝ η z (0,1)

theorem radial_integrable (p : Polar G x) (hw : Weight η) (hs : tsupport η ⊆ patch) :
    Integrable (radial G x η) := by
  let D (z : ℝ × ℝ) := fderiv ℝ η z (0,1)
  let F (z : ℝ × ℝ) := (2*sin z.1*base G x z.2 0) * D z
  have hf := (ordered p).rising 0
  have hd : Continuous D := (hw.smooth.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hm : Measurable F :=
    ((measurable_const.mul (Real.continuous_sin.measurable.comp measurable_fst)).mul
      (hf.mono.measurable.comp measurable_snd)).mul hd.measurable
  have hi : Integrable F := by
    refine (hw.integrable_deriv.norm.const_mul (2*size G x)).mono' hm.aestronglyMeasurable
      (.of_forall fun z => ?_)
    dsimp only [F,D]
    rw [norm_mul,norm_mul,norm_mul,Real.norm_of_nonneg (hf.nonneg _),Real.norm_of_nonneg zero_le_two]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have ha : 2 * ‖sin z.1‖ ≤ 2 := by
      rw [Real.norm_eq_abs]
      exact mul_le_of_le_one_right zero_le_two (abs_sin_le_one _)
    exact mul_le_mul ha (hf.bound _) (hf.nonneg _) zero_le_two
  refine hi.congr (.of_forall fun z => ?_)
  dsimp only [F,D,radial]
  by_cases hz : z ∈ tsupport η
  · rw [base_disk p (hs hz).2]
  simp [fderiv_of_notMem_tsupport ℝ hz]

theorem slice_limit (p : Polar G (ξ T)) (hg : Rotations G ξ)
    (hw : Weight η) (hs : tsupport η ⊆ patch) (θ : ℝ) :
    Tendsto (fun h => -(2*π)*response G (ξ T) θ (fun r => η (θ,r)) h) (𝓝[>] 0)
      (𝓝 (∫ r, radial G (ξ T) η (θ,r))) := by
  by_cases ht : θ ∈ belt
  · have hl := (response_limit p hg ht (test_smooth hw θ) (test_support hs θ)).const_mul (-(2*π))
    have he : (∫ r, radial G (ξ T) η (θ,r)) =
        (2*sin θ) * ∫ r, deriv (fun t => η (θ,t)) r * Corner.disk G (ξ T) r := by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun r => ?_)
      dsimp only [radial]
      rw [test_deriv hw]
      ring
    rw [he]
    convert hl using 2
    field_simp
  have he (r : ℝ) : (θ,r) ∉ tsupport η := fun hz => ht (hs hz).1
  simp only [radial,response,image_eq_zero_of_notMem_tsupport (he _),zero_mul,integral_zero,
    mul_zero,fderiv_of_notMem_tsupport ℝ (he _),zero_apply]
  exact tendsto_const_nhds

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Latitude
