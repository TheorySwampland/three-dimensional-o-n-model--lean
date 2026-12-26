module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Heat.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Heat.Reconstruction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Variation
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Heat.Integral
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Heat.Radial
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Heat.Sampling
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Heat.Transform
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Heat.Uniqueness
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Heat.Homogeneous

/-! Compare the radial kernels of two different subsequential limits.
Only the variances of the dilated Gaussian probe enter the comparison.
The resulting uniqueness is first used at the level of grid readings. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Heat

open Critical Critical.Interaction NonGaussian Collision Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {Δ : ℝ}
  {μ η : FieldLaw 2} {K L : Shape}

theorem same (hp : GaussianProbe p) (hm : Reads p Δ μ) (hn : Reads p Δ η)
    (hk : Represents μ K) (hl : Represents η L) (hr : Radial K) (hs : Radial L)
    {x y : Point 2} (hxy : x ≠ y) : K x y = L x y := by
  obtain ⟨k, hkc, hke⟩ := hr
  obtain ⟨l, hlc, hle⟩ := hs
  have hw (r : Spacing) :
      Integrable (fun z => (k - l) (radius z) * weight r.val z) ∧
      (∫ z, (k - l) (radius z) * weight r.val z) = 0 := by
    obtain ⟨c, hc, h⟩ := transform hp r
    obtain ⟨hki, hk'⟩ := h hk hke
    obtain ⟨hli, hl'⟩ := h hl hle
    simp only [Pi.sub_apply, sub_mul]
    refine ⟨hki.sub hli, ?_⟩
    rw [integral_sub hki hli, sub_eq_zero]
    exact mul_left_cancel₀ hc.ne' (hk'.symm.trans
      ((hm r).trans ((hn r).symm.trans hl')))
  rw [hke _ _ hxy, hle _ _ hxy]
  exact sub_eq_zero.mp (weight_unique (hkc.sub hlc) (fun r => (hw r).1)
    (fun r => (hw r).2) _ (radius_pos (sub_ne_zero.mpr hxy)))

theorem sample_cluster (h : Regular ν (probeUnit ν S p) Δ) (hS : IsRawField S) (hp : p ≠ 0)
    (a : ℕ → Spacing) (ha : Vanishing a)
    (hl : HasFieldLimit atTop (fun j => law ν S (probeUnit ν S p) (a j)) μ) :
    ∃ K : Shape, Sampled ν (probeUnit ν S p) a K ∧ Represents μ K ∧ Radial K := by
  obtain ⟨K, hk, hpair⟩ := sample h hS ha hl
  exact ⟨K, hk, integrate h hS ha hl hk,
    radial h ha hk hpair (cluster_reconstructs h.free hS hp ⟨a, ha, hl.1⟩)⟩

/-- Arbitrary sequences have subsequences converging to the same kernel.
This conclusion concerns just the two-point functions. -/
theorem common_grid (h : Regular ν (probeUnit ν S p) Δ) (hS : IsRawField S)
    (hp : GaussianProbe p)
    (hr : ∀ r : Spacing, Tendsto (fun a => probeNorm ν S p (Dilation.mesh r a) /
      probeNorm ν S p a) atBot (𝓝 (r.val ^ Δ))) :
    ∃ K : Shape, GridLimit ν (probeUnit ν S p) K ∧ Radial K := by
  obtain ⟨μ, hm⟩ := cluster_nonempty h.free hS hp.ne_zero
  obtain ⟨a, ha, hl⟩ := cluster_limit h.free hS hp.ne_zero hm
  obtain ⟨K, _, hk, hkr⟩ := sample_cluster h hS hp.ne_zero a ha hl
  refine ⟨K, gridLimit_of_tendsto h (fun x y hxy => tendsto_of_subseq_tendsto ?_), hkr⟩
  intro b hb
  have hv : Vanishing b := tendsto_spacing_zero.comp hb
  obtain ⟨j, η, hj, ht, _⟩ := probe_extract h.free hS hp.ne_zero hv
  obtain ⟨L, hg, he, hs⟩ := sample_cluster h hS hp.ne_zero (b ∘ j) (hv.subseq hj) ht
  have hn : η ∈ clusterLaws ν S p := ⟨_, hv.subseq hj, ht.1⟩
  rw [same hp (reads h.free hS hp.ne_zero hr hm) (reads h.free hS hp.ne_zero hr hn)
    hk he hkr hs hxy]
  exact ⟨j, hg x y hxy⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Heat
