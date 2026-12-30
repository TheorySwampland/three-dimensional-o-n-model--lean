module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Latitude.Slice
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Slope.Layer
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The weighted first variation of the actual short tube. The two
profile errors are constant displacements of the radial argument.
An arbitrary signed test is the difference of two nonnegative ones. -/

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
    {G : Ground H} {x : H} {ξ : ℝ → H} {T c : ℝ} {η : ℝ → ℝ}

open Corner.Average (OrderedLayer Window avg)
open MeasureTheory
open UniqueCFT.Entropy.Sweep (orientation)

variable {K B : ℝ} {f : C(Circle, ℝ)}

theorem mean_shift (ht : θ ∈ belt) (c : ℝ) :
    (∫ z, (bump θ + ContinuousMap.const Circle c) z ∂orientation) = sin θ / π + c := by
  have hi := (bump θ).continuous.integrable_of_hasCompactSupport
    (μ := orientation) (HasCompactSupport.of_compactSpace _)
  simp only [ContinuousMap.add_apply,ContinuousMap.const_apply]
  rw [integral_add hi (integrable_const _),mean ht,integral_const,probReal_univ,one_smul]

theorem eventually_short (he : 0 < ε) (hb : ε ≤ 1) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), Short ε h := by
  have ht : Tendsto (fun h => h) (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,ht.eventually_lt_const
    (show 0 < ε/100 by linarith)] with h hh hl using ⟨he,hb,hh,hl⟩

private theorem nonnegative (p : Polar G (ξ T)) (hg : Rotations G ξ)
    (ht : θ ∈ belt) (hη : ContDiff ℝ 1 η) (hs : tsupport η ⊆ widths) (hn : 0 ≤ η) :
    Tendsto (response G (ξ T) θ η) (𝓝[>] 0)
      (𝓝 ((-∫ r, deriv η r * Corner.disk G (ξ T) r) * (sin θ/π))) := by
  obtain ⟨K,w⟩ := Corner.Average.window (by norm_num : (49/100 : ℝ) < 52/100) hη.continuous hs hn
  let D := -∫ r, deriv η r * Corner.disk G (ξ T) r
  have hm (c : ℝ) : Tendsto
      (fun h => variation (base G (ξ T)) η h (bump θ + ContinuousMap.const Circle c))
      (𝓝[>] (0:ℝ)) (𝓝 (D * (sin θ/π+c))) := by
    rw [← mean_shift ht]
    exact sliced_profile p hη hs _
  refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
  obtain ⟨ε,he,hb⟩ := Corner.Average.choose_error (|D|+δ/2) (half_pos hδ)
  have hu : ε ≤ 1 := by
    apply le_of_mul_le_mul_right _ (half_pos hδ)
    linarith only [hb,mul_nonneg he.le (abs_nonneg D)]
  have h₁ : D * (sin θ/π) - δ < D * (sin θ/π + -ε) := by
    linarith only [hb,hδ,mul_pos he hδ,mul_le_mul_of_nonneg_left (le_abs_self D) he.le]
  have h₂ : D * (sin θ/π + ε) < D * (sin θ/π) + δ := by
    linarith only [hb,hδ,mul_pos he hδ,mul_le_mul_of_nonneg_left (le_abs_self D) he.le]
  filter_upwards [eventually_short he hu,(hm (-ε)).eventually_const_lt h₁,
    (hm ε).eventually_lt_const h₂] with h l hl hr
  obtain ⟨ha,hd⟩ := l.slice p hg ht w
  rw [Real.dist_eq,abs_lt]
  exact ⟨by linarith only [hl.trans_le ha],by linarith only [hd.trans_lt hr]⟩

theorem base_disk (p : Polar G x) (hr : r ∈ widths) :
    base G x r 0 = Corner.disk G x r :=
  Corner.Shape.value_zero local_room.toZone (local_room.inside hr) G p.unit

theorem integral_disk (p : Polar G x) (hη : Continuous η) (hs : tsupport η ⊆ widths) :
    Integrable fun r => η r * Corner.disk G x r := by
  have hc : HasCompactSupport η := isCompact_Icc.of_isClosed_subset (isClosed_tsupport η)
    ((show tsupport η ⊆ Ioo _ _ from hs).trans Ioo_subset_Icc_self)
  refine (Corner.Average.integrable hη hc ((ordered p).rising 0).mono).congr
    (.of_forall fun r => ?_)
  dsimp only
  by_cases hr : r ∈ tsupport η
  · rw [base_disk p (hs hr)]
  · rw [image_eq_zero_of_notMem_tsupport hr,zero_mul,zero_mul]

theorem response_limit (p : Polar G (ξ T)) (hg : Rotations G ξ)
    (ht : θ ∈ belt) (hη : ContDiff ℝ 1 η) (hs : tsupport η ⊆ widths) :
    Tendsto (response G (ξ T) θ η) (𝓝[>] 0)
      (𝓝 ((-∫ r, deriv η r * Corner.disk G (ξ T) r) * (sin θ/π))) := by
  obtain ⟨F,L,rfl,hF,hs₁,hn₁,hL,hs₂,hn₂⟩ := Corner.Average.split_test hη hs
  have h₁ := integral_disk p hF.continuous_deriv_one ((tsupport_deriv_subset).trans hs₁)
  have h₂ := integral_disk p hL.continuous_deriv_one ((tsupport_deriv_subset).trans hs₂)
  have he : (∫ r, deriv (F-L) r * Corner.disk G (ξ T) r) =
      (∫ r, deriv F r * Corner.disk G (ξ T) r) - ∫ r, deriv L r * Corner.disk G (ξ T) r := by
    rw [← integral_sub h₁ h₂]
    refine integral_congr_ae (.of_forall fun r => ?_)
    dsimp only
    rw [deriv_sub (hF.differentiable one_ne_zero r) (hL.differentiable one_ne_zero r),sub_mul]
  rw [he,show ∀ u v w : ℝ, -(u-v)*w = -u*w - -v*w from fun u v w => by ring]
  refine ((nonnegative p hg ht hF hs₁ hn₁).sub (nonnegative p hg ht hL hs₂ hn₂)).congr fun h => ?_
  rw [response,response,response,← mul_sub,← integral_sub (integral_response p ht h hF.continuous hs₁)
    (integral_response p ht h hL.continuous hs₂)]
  simp only [Pi.sub_apply,sub_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Latitude
