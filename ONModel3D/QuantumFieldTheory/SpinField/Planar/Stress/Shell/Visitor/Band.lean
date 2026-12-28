module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Visitor.Zone
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Visitor.Schedule

/-!
# Uniform physical readings at a fixed order

Compactness upgrades every moving-site limit to a uniform error on a
bounded family of separated stress centers and magnetic sites.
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

namespace Visitor

open Insertion.Radial (Index color dir)
open ContactGrid (spinWord)
open scoped InnerProductSpace

variable {m J : ℕ} {a : ℕ → Spacing} {R : ℕ → ℕ+} {t : ℝ}
    {p : Point 2 × Config 2 m} {q : ℕ → Site × (Fin m → Site)}

theorem single_uniform (hν : IsFreeBoundaryState betaChi ν) (hS : Scaling.IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (A : Tensor) (B : ℝ)
    (l : Fin m → Fin 2) (J : ℕ) :
    TendstoUniformlyOn (fun t p =>
      splitStress (magneticExtension K) Δ B (Real.sqrt 2 * t) A p.1 (.inl ∘ l) p.2)
      (Shear.single K Δ B A l) (𝓝[>] 0) (zone m J) := by
  have hu := Shear.uniform_single_of_scaling hν hS h A B l
    (zone_compact m J) (fun _ hp => zone_distinct hp)
  exact Metric.tendstoUniformlyOn_iff.mpr fun d hd =>
    (UniqueCFT.tendsto_pos_mul_zero (by positivity : 0 < Real.sqrt 2)).eventually
      (Metric.tendstoUniformlyOn_iff.mp hu d hd)

theorem single_continuousOn (hν : IsFreeBoundaryState betaChi ν) (hS : Scaling.IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (A : Tensor) (B : ℝ)
    (l : Fin m → Fin 2) (J : ℕ) :
    ContinuousOn (Shear.single K Δ B A l) (zone m J) := by
  refine (single_uniform hν hS h A B l J).continuousOn (Eventually.frequently ?_)
  filter_upwards [points_distinct m J] with t ht
  simp only [split_eq]
  refine continuousOn_finsetSum _ fun i _ => continuousOn_const.mul ?_
  have he : Continuous (fun p : Point 2 × Config 2 m => points t p i) :=
    (continuous_fst.add continuous_const).finCons (A := fun _ : Fin (m+2) => Point 2)
      ((continuous_fst.sub continuous_const).finCons (A := fun _ : Fin (m+1) => Point 2)
        continuous_snd)
  rw [← magneticExtension_spin K (m+2) (labels l i)]
  exact ((magneticExtension_conformal hν hS h).smooth _ _).continuousOn.comp
    he.continuousOn fun p hp => ht p hp i

theorem single_continuousAt (hν : IsFreeBoundaryState betaChi ν) (hS : Scaling.IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (A : Tensor) (B : ℝ)
    (l : Fin m → Fin 2) (hd : Function.Injective (Fin.cons p.1 p.2)) :
    ContinuousAt (Shear.single K Δ B A l) p := by
  obtain ⟨J, hJ⟩ := (eventually_zone tendsto_id hd).exists
  exact (single_continuousOn hν hS h A B l J).continuousAt hJ

theorem samples_uniform (hν : IsFreeBoundaryState betaChi ν) (hS : Scaling.IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ha : Vanishing a)
    (A : Tensor) (B : ℝ) (l : Fin m → Fin 2) (J : ℕ) (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ᶠ k in atTop, ∀ w, locate (a k) w ∈ zone m J →
      |sample ν Δ B z (a k) (width t (a k)) A l w -
        Shear.single K Δ B A l (locate (a k) w)| ≤ ε := by
  filter_upwards [points_distinct m J, self_mem_nhdsWithin,
    Metric.tendstoUniformlyOn_iff.mp (single_uniform hν hS h A B l J) ε hε] with t ht hp hu
  by_contra! hf
  have hb (j : ℕ) : ∃ k ≥ j, ∃ w, locate (a k) w ∈ zone m J ∧
      ε < |sample ν Δ B z (a k) (width t (a k)) A l w -
        Shear.single K Δ B A l (locate (a k) w)| := by
    obtain ⟨k, hk, hj⟩ := (hf.and_eventually (eventually_ge_atTop j)).exists
    exact ⟨k, hj, hk⟩
  choose u hu' w hw he using hb
  have hg : Tendsto u atTop atTop := tendsto_atTop_mono hu' tendsto_id
  obtain ⟨p, hmem, φ, hφ, hl⟩ := (zone_compact m J).tendsto_subseq hw
  have hs := hg.comp hφ.tendsto_atTop
  have hm := sample_limit (q := w ∘ φ) (spinKernelLimit_of_conformal hν hS h (m+2))
    (ha.comp hs) hp ((spread_tendsto ha hp).comp hs) hl (ht p hmem) Δ B A l
  have hc := (single_continuousAt hν hS h A B l (zone_distinct hmem)).tendsto.comp hl
  have hd := hu p hmem
  rw [Real.dist_eq, abs_sub_comm] at hd
  obtain ⟨j, hj⟩ := ((hm.sub hc).abs.eventually_le_const hd).exists
  exact (he (φ j)).not_ge hj


end Visitor

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell
end
