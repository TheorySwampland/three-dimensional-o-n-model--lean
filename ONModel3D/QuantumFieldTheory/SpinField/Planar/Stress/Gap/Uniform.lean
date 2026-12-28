module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Trial
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Uniform

/-!
# Uniformity of a split on separated magnetic configurations

Compact magnetic configurations keep all exterior legs away from the
two new points. The radial estimate for the conformal kernel controls
the point-splitting error on each such compact family.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open Critical Scaling NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

namespace Gap

open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ}
    {G : ScalarStressKernel 2 (Fin 2)} {T : Insertion}
    {c : Part} {n k : ℕ → ℕ} {Z Y : Local c n}

variable {m J : ℕ} {d : ℝ}

theorem band_not_mem {y : Config 2 m} (hy : y ∈ band m J) {v : Point 2}
    (hv : (J : ℝ) * ‖v‖ < 1) : v ∉ Set.range y := by
  rintro ⟨i, rfl⟩
  have he := hy.2 i.succ 0 (Fin.succ_ne_zero i)
  simp only [withCenter, Fin.cons_succ, Fin.cons_zero, dist_zero_right] at he
  exact hv.not_ge he

theorem shifted_distinct (m J : ℕ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ (j : Fin 3) (s : Bool), ∀ y ∈ band m J,
      Function.Injective (shifted t y j s) := by
  refine eventually_all.mpr fun j => eventually_all.mpr fun s => ?_
  have hq : Tendsto (fun t : ℝ => (J : ℝ) * ‖(Real.sqrt 2 * t) • faceDirection j s‖)
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero, zero_smul, norm_zero] using!
      (((show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).const_mul
        (Real.sqrt 2)).smul_const (faceDirection j s)).norm.const_mul (J : ℝ)
  filter_upwards [hq.eventually_lt_const zero_lt_one, self_mem_nhdsWithin] with t he ht
  intro y hy
  have hp : 0 < t := ht
  let v := (Real.sqrt 2 * t) • faceDirection j s
  have hv : v ≠ 0 := smul_ne_zero (by positivity) (faceDirection_ne_zero j s)
  apply Fin.cons_injective_iff.mpr
  constructor
  · rintro ⟨i, hi⟩
    cases i using Fin.cases with
    | zero => exact hv (neg_eq_self.mp hi)
    | succ i => exact band_not_mem hy he ⟨i, hi⟩
  · apply Fin.cons_injective_iff.mpr
    exact ⟨band_not_mem hy (by rw [norm_neg]; exact he),
      (Fin.cons_injective_iff.mp (band_distinct hy)).2⟩

theorem split_uniform (hg : G.IsConformal (fun _ => Δ)) (hs : HasPointSplitting G Δ B)
    (c : Part) (l : Fin m → Fin 2) (J : ℕ) (hd : 0 < d) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ y ∈ band m J,
      |splitStress G Δ B (Real.sqrt 2 * t) (polarization c) 0 (.inl ∘ l) y -
        target G c l y| < d := by
  let L : Set (Point 2 × Config 2 m) := (fun y => (0, y)) '' band m J
  have hL : IsCompact L := (band_compact m J).image (continuous_const.prodMk continuous_id)
  have hsep : ∀ p ∈ L, Function.Injective (Fin.cons p.1 p.2) := by
    rintro _ ⟨y, hy, rfl⟩
    exact band_distinct hy
  let A := polarization c
  have ha : A.IsSymm := polarization_symm c
  have hc := Insertion.Radial.uniform_cauchy hg A
    ⟨_, Insertion.Radial.profile_tendsto hs ha A⟩ l hL hsep
  have hu := hc.tendstoUniformlyOn_of_tendsto
    (fun p hp => hs m (.inl ∘ l) p.2 p.1 (hsep p hp) A ha)
  have ht : Tendsto (fun t : ℝ => Real.sqrt 2 * t) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [mul_zero] using!
        (show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).const_mul
          (Real.sqrt 2)
    · filter_upwards [self_mem_nhdsWithin] with t ht'
      exact mul_pos (by positivity) ht'
  filter_upwards [ht.eventually (Metric.tendstoUniformlyOn_iff.mp hu d hd)] with t h
  intro y hy
  have he := h (0, y) ⟨y, hy, rfl⟩
  rw [dist_comm, Real.dist_eq] at he
  exact he

theorem Single.of_tensor (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hT : IsConformalStressTensor μ K Δ B G T) : Single K Δ B G where
  magnetization := hT.magnetization
  continuous c _ l _ hy := target_continuousAt hT.conformal c l hy
  uniform c _ l J _ hd := split_uniform hT.conformal hT.splitting c l J hd
  ray c _ ht := moving_normalization hT.threePoint h.normalization (one_half_pos.trans h.lower) c ht

end Gap

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end
