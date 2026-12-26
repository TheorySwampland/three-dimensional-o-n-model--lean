module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Root
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Interior
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Strict
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Witness

/-! Add the same small positive cutoff to the two windows. A single
known non-Gaussian cluster point suffices to ensure a positive reading
for every cluster point when the lattice test holds. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero

open Critical NonGaussian Collision Filter QFTInfra.Foundation
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {D : Set (Point 2)}
  {A : Source} {ε : ℝ}

theorem small_smul (he : 0 < ε) (B : Source) :
    ∃ c : ℝ, 0 < c ∧ size (c • B) < ε := by
  have hp := add_pos_of_nonneg_of_pos (size_nonneg B) zero_lt_one
  let c := ε / (size B + 1)
  have hc : 0 < c := div_pos he hp
  refine ⟨c, hc, ?_⟩
  rw [size_smul hc.le]
  exact (mul_lt_mul_of_pos_left (lt_add_one _) hc).trans_eq (div_mul_cancel₀ _ hp.ne')

theorem positive_patch (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (ho : IsOpen D) (hne : D.Nonempty) (ha : SupportedIn D A)
    (he : 0 < ε) :
    ∃ B ∈ patch D A ε, (∀ᶠ r in 𝓝 (⟨1, one_pos⟩ : Spacing), rescale r B ∈ patch D A ε) ∧
      ∃ μ ∈ clusterLaws ν S p, 0 < first μ B := by
  obtain ⟨W, hw, hw', U, hu, hus, huW⟩ := reserve ho hne ha
  obtain ⟨c, hc, hs⟩ := small_smul he (fun _ => W)
  have hb : SupportedIn D (fun _ => c • W) := hw.smul hc.le
  obtain ⟨μ, hm, hk⟩ := strict_cluster hν hS hp
  have hg := cluster_regular hν hS hp hm
  exact ⟨_, ⟨_, hb, hs, rfl⟩, interior ho ha hw hu hus huW hc hs,
    μ, hm, first_pos_of_strict hg (ha.add hb).valid
      (strict_coefficient hg hk ha.valid (hb.valid 0) (smul_ne_zero hc.ne' hw'))⟩

/-- Keep the whole relative neighborhood of the dilation orbit and
a single strictly positive limit at its center. -/
theorem positive_parameter (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (ho : IsOpen D) (hne : D.Nonempty) (ha : SupportedIn D A)
    (hl : LocalConvergence ν S p D A) :
    ∃ B : Source, SupportedIn D B ∧
      (∃ t : ℝ, 0 < t ∧ Tendsto (parameter ν S p B) atBot (𝓝 t)) ∧
      ∀ᶠ r in 𝓝 (⟨1, one_pos⟩ : Spacing),
        ∃ s : ℝ, Tendsto (parameter ν S p (rescale r B)) atBot (𝓝 s) := by
  obtain ⟨ε, he, h⟩ := hl
  have ht (B) (hb : B ∈ patch D A ε) : ∃ t : ℝ, Tendsto (parameter ν S p B) atBot (𝓝 t) := by
    obtain ⟨C, hc, hs, rfl⟩ := hb
    exact h C hc hs
  obtain ⟨B, hb, hr, μ, hm, hpos⟩ := positive_patch hν hS hp ho hne ha he
  obtain ⟨t, hu⟩ := ht B hb
  have hv := supported_of_patch ha hb
  exact ⟨B, hv, ⟨t, hpos.trans_eq (first_eq_of_cluster hν hS hp hm hv.valid hu), hu⟩,
    hr.mono fun _ h' => ht _ h'⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero
