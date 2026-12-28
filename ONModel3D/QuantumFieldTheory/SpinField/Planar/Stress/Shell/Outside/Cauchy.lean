module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Outside.Difference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Uniform

/-!
# Cauchy convergence from the difference of the two radial packets
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open Critical.Interaction hiding radius
open Construction QFTInfra.CFT QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {K : Kernel 2} {Δ B ε : ℝ} {μ : FieldLaw 2} {S : Scaling.LatticeFamily}
    {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}

open ContactGrid (spinWord spinWord_bounded)
open Construction.Response (mesh mesh_val mesh_vanishing)
open QFTInfra.LatticeMaximalCorrelation (Normal axisReflection)

namespace Outside

variable {m : ℕ} {n : ℕ → ℕ} {c : Part} {Z : Gap.Local c n}
    {G : ScalarStressKernel 2 (Fin 2)} {p : ℝ} {y : Config 2 (m+1)}

open Insertion.Radial (profile)
open Plane (packet)

variable {l : Fin m → Fin 2}

theorem Control.exists_limit (hc : Control G c l y K Δ)
    (hν : IsFreeBoundaryState betaChi ν) (hS : Scaling.IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (A : Tensor) (B : ℝ) :
    ∃ u : ℝ, Tendsto (response G c Δ B A l y) (𝓝[>] 0) (𝓝 u) := by
  obtain ⟨D, _, hd⟩ := hc
  have hg := magneticExtension_conformal hν hS h
  obtain ⟨v, hv⟩ := Shear.profile_of_scaling hν hS h hg
    (fun l x _ => congrFun (magneticExtension_spin K 4 l) x) A B
  let r (t : ℝ) := Real.sqrt 2 * t
  let f : Filter ℝ := 𝓝[>] 0
  have hr : Tendsto r f (𝓝 0) := by
    simpa [r] using (show Tendsto (fun t : ℝ => t) f (𝓝 0) from
      nhdsWithin_le_nhds).const_mul (Real.sqrt 2)
  have he : ∀ᶠ t in f, 0 < r t ∧ r t ≤ 1 / 2 := by
    filter_upwards [self_mem_nhdsWithin, hr.eventually_le_const (by norm_num : (0:ℝ) < 1 / 2)]
      with t ht ht'
    exact ⟨mul_pos (by positivity) ht, ht'⟩
  have hs (i j : ℝ × ℝ → ℝ) (hi : Tendsto i (f ×ˢ f) f) (hj : Tendsto j (f ×ˢ f) f) :
      Tendsto (fun u => profile (magneticExtension K) Δ B A A (r (i u) * r (j u))) (f ×ˢ f)
        (𝓝 v) := by
    refine hv.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
    · simpa only [mul_zero] using! (hr.comp hi).mul (hr.comp hj)
    · filter_upwards [hi.eventually he, hj.eventually he] with u hu hu'
      exact mul_pos hu.1 hu'.1
  have hlim := (((hs Prod.fst Prod.fst tendsto_fst tendsto_fst).sub
    ((hs Prod.snd Prod.fst tendsto_snd tendsto_fst).const_mul 2)).add
      (hs Prod.snd Prod.snd tendsto_snd tendsto_snd)).mul_const D
  rw [show (v - 2*v + v)*D = 0 by ring] at hlim
  apply CompleteSpace.complete
  refine cauchy_map_iff.mpr ⟨inferInstance, tendsto_uniformity_iff_dist_tendsto_zero.mpr ?_⟩
  have hh := hlim.sqrt
  rw [Real.sqrt_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (Eventually.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [he.prod_mk he] with u hu
  have h₁ := hu.1
  have h₂ := hu.2
  have hb := hd (difference (packet Δ B A h₁.1 h₁.2) (packet Δ B A h₂.1 h₂.2))
  rw [difference_value, packet_value, packet_value, difference_form hg,
    Plane.packet_radial hg, Plane.packet_cross hg, Plane.packet_radial hg] at hb
  rw [Real.dist_eq]
  exact (Real.sqrt_sq_eq_abs _).symm.trans_le (Real.sqrt_le_sqrt hb)

end Outside


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell
end
