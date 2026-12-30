module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Latitude.Measurable
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Latitude.Test
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Integrating the first variation over the latitude parameter.
The actual table involves the difference between the arcs of lengths
2h and h, and has exactly the same limit as the quotient at zero. -/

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

/-- The contribution of an arc of length h with the joint test. -/
def total (G : Ground H) (x : H) (η : ℝ × ℝ → ℝ) (h : ℝ) : ℝ :=
  ∫ z, η z * tubeCost G x z.1 z.2 h

/-- The negative short-end correction in the integer table. -/
def secant (G : Ground H) (x : H) (η : ℝ × ℝ → ℝ) (h : ℝ) : ℝ :=
  -(2*π)/h * (total G x η (2*h) - total G x η h)

private def quotient (G : Ground H) (x : H) (η : ℝ × ℝ → ℝ) (h : ℝ) : ℝ :=
  -(2*π) * (h⁻¹ * (total G x η h - ∫ z, η z * base G x z.2 0))

variable [TopologicalSpace.SeparableSpace H]

private theorem joint_limit (p : Polar G (ξ T)) (hg : Rotations G ξ)
    (q : Seamless (planeNet G.net)) (hw : Weight η) (hs : tsupport η ⊆ patch) :
    Tendsto (quotient G (ξ T) η) (𝓝[>] 0) (𝓝 (∫ z, radial G (ξ T) η z)) := by
  let F (h θ : ℝ) := -(2*π)*response G (ξ T) θ (fun r => η (θ,r)) h
  have he (h : ℝ) (l : Short 1 h) : quotient G (ξ T) η h = ∫ θ, F h θ := by
    have hi := l.weighted p hg q hw hs
    have hj := weighted_base p hw hs
    simp only [quotient,total,F,response,integral_const_mul,← integral_sub hi hj,← mul_sub]
    rw [Measure.volume_eq_prod,integral_prod _ (l.weighted_response p hg q hw hs)]
  rw [Measure.volume_eq_prod,integral_prod _ (radial_integrable p hw hs)]
  have hl := eventually_short one_pos le_rfl
  refine Tendsto.congr' (hl.mono fun h l => (he h l).symm) ?_
  obtain ⟨K,hk,hb⟩ := test_bound hw
  refine tendsto_integral_filter_of_dominated_convergence (F := F)
    (belt.indicator fun _ => 2*π*(4*K*size G (ξ T))) ?_ ?_ ?_ (.of_forall (slice_limit p hg hw hs))
  · filter_upwards [hl] with h l
    have hi := (l.weighted_response p hg q hw hs).integral_prod_left
    exact ((hi.const_mul h⁻¹).const_mul (-(2*π))).aestronglyMeasurable
  · filter_upwards [hl] with h l
    refine .of_forall fun θ => ?_
    by_cases ht : θ ∈ belt
    · dsimp only [F]
      rw [indicator_of_mem ht,norm_mul,Real.norm_eq_abs,abs_neg,abs_of_pos (mul_pos two_pos pi_pos),
        Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (l.bound_response p hg ht (test_smooth hw θ).continuous
        (test_support hs θ) hk (fun r => hb (θ,r))) (mul_pos two_pos pi_pos).le
    have hz (r : ℝ) : η (θ,r) = 0 :=
      image_eq_zero_of_notMem_tsupport fun hr => ht (hs hr).1
    simp [F,response,hz,indicator_of_notMem ht]
  · exact (integrable_indicator_iff measurableSet_Ioo).mpr (integrableOn_const measure_Ioo_lt_top.ne)

theorem secant_limit (p : Polar G (ξ T)) (hg : Rotations G ξ)
    (q : Seamless (planeNet G.net)) (hw : Weight η) (hs : tsupport η ⊆ patch) :
    Tendsto (secant G (ξ T) η) (𝓝[>] 0) (𝓝 (∫ z, radial G (ξ T) η z)) := by
  have ht := joint_limit p hg q hw hs
  have hd : Tendsto (fun h : ℝ => 2*h) (𝓝[>] 0) (𝓝[>] 0) := by
    have hi : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    exact tendsto_nhdsWithin_iff.mpr ⟨by simpa using hi.const_mul 2,
      (eventually_mem_nhdsWithin).mono fun _ hh => mul_pos two_pos hh⟩
  have hu := ((ht.comp hd).const_mul 2).sub ht
  rw [show ∀ x : ℝ, 2*x-x = x from fun x => by ring] at hu
  refine hu.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh' : 0 < h := hh
  dsimp only [Function.comp_apply,quotient,secant]
  field_simp
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Latitude
