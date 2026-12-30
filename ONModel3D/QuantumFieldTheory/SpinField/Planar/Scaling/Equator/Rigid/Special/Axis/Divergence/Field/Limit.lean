module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.Time
import Mathlib.Topology.UniformSpace.Cauchy

/-! The report vectors converge as the width vanishes, at every positive time.
The limit is the traceless stress on the physical space, and the error is
a power of the width times a power of the inverse time. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field

open Critical NonGaussian MeasureTheory Filter QFTInfra.Foundation
open Recovery.Plane (Realization)
open Equator.Loop.Time
open Slice
open Stress StatisticalMechanics.PhaseDiagram
open Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Response (mesh)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Ultrafilter Light.Index}
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {Q : FieldLaw 2} {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure Q π G (fun n => Recovery.Strong.Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hu : (U : Filter ℕ) ≤ atTop) (hv : (V : Filter Light.Index) ≤ Light.mesh U)
    (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)
    (W : Grid.Window) (Y : Grid.Marks) (k : ℕ) (hk : 1 ≤ (k:ℝ)) (A : ℝ)

/-- The widths tend to zero. -/
@[expose] def widths : Filter Spacing := comap Subtype.val (𝓝[>] (0:ℝ))

instance : NeBot widths := by
  refine comap_neBot_iff_frequently.mpr (Eventually.frequently ?_)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact ⟨⟨ε,hε⟩,rfl⟩

theorem widths_small {η c : ℝ} (hη : 0 < η) (hc : 0 < c) : ∀ᶠ ε in widths, ε.val^η ≤ c := by
  have h : Tendsto (fun ε : ℝ => ε^η) (𝓝[>] 0) (𝓝 0) := by
    have := (Real.continuousAt_rpow_const 0 η (.inr hη.le)).tendsto
    rw [Real.zero_rpow hη.ne'] at this
    exact this.mono_left nhdsWithin_le_nhds
  exact tendsto_comap.eventually (h.eventually_le_const hc)

theorem widths_rate {η : ℝ} (hη : 0 < η) : Tendsto (fun ε : Spacing => ε.val^η) widths (𝓝 0) := by
  have := (Real.continuousAt_rpow_const 0 η (.inr hη.le)).tendsto
  rw [Real.zero_rpow hη.ne'] at this
  exact (this.mono_left nhdsWithin_le_nhds).comp tendsto_comap

/-- One component of the traceless stress on the physical space. -/
@[expose] def stress (x : Point 2) (i j : Fin 3) : Light.Plane.Hilbert hν hv (ht.mono_left hu) :=
  limUnder widths fun ε => wave r hν hS ha hl hn hu hv ht he W Y k hk A ε x i j

variable {W Y k hk A} {p : RealTest} {n : ℕ → ℕ} {η d B : ℝ}

theorem stress_limit (K : Comparison ν W Y k hk A η d B) (hp : p ≠ 0) (hn' : Tendsto n atTop atTop)
    (hl' : Tendsto (fun i => law ν S (probeUnit ν S p) (mesh (n i))) atTop (𝓝 Q))
    (hQ : Q ∈ clusterLaws ν S p) {x : Point 2} (hx : 0 < x 0) (i j : Fin 3) :
    Tendsto (fun ε => wave r hν hS ha hl hn hu hv ht he W Y k hk A ε x i j) widths
      (𝓝 (stress r hν hS ha hl hn hu hv ht he W Y k hk A x i j)) := by
  let τ := min 1 (x 0)
  have hτ : 0 < τ := lt_min one_pos hx
  have hd := K.room
  have hB := K.size
  let c := B * τ⁻¹^30
  have hc : 0 < c := by have := inv_pos.mpr hτ; positivity
  refine Cauchy.le_nhds_lim (Metric.cauchy_iff.mpr ⟨inferInstance,fun e h => ?_⟩)
  have hs := (widths_small K.rate (mul_pos hd hτ)).and
    (widths_small K.rate (show 0 < e/(4*c) by positivity))
  refine ⟨_,image_mem_map hs,?_⟩
  rintro _ ⟨ε,⟨h₁,h₂⟩,rfl⟩ _ ⟨ε',⟨h₃,h₄⟩,rfl⟩
  rw [dist_eq_norm]
  refine (wave_far r hν hS ha hl hn hu hv ht he K hp hn' hl' hQ hτ (min_le_left _ _)
    (min_le_right _ _) h₁ h₃ i j).trans_lt ?_
  have h₅ : c * (ε.val^η + ε'.val^η) ≤ c * (e/(4*c) + e/(4*c)) :=
    mul_le_mul_of_nonneg_left (add_le_add h₂ h₄) hc.le
  refine h₅.trans_lt ?_
  have h₆ : c * (e/(4*c) + e/(4*c)) = e/2 := by field_simp; norm_num
  rw [h₆]
  exact half_lt_self h

/-- The rate of convergence at all times from τ on. -/
theorem stress_error (K : Comparison ν W Y k hk A η d B) (hp : p ≠ 0) (hn' : Tendsto n atTop atTop)
    (hl' : Tendsto (fun i => law ν S (probeUnit ν S p) (mesh (n i))) atTop (𝓝 Q))
    (hQ : Q ∈ clusterLaws ν S p) {x : Point 2} {τ : ℝ} (hτ : 0 < τ) (hτ₁ : τ ≤ 1) (hx : τ ≤ x 0)
    {ε : Spacing} (hε : ε.val^η ≤ d*τ) (i j : Fin 3) :
    ‖wave r hν hS ha hl hn hu hv ht he W Y k hk A ε x i j -
      stress r hν hS ha hl hn hu hv ht he W Y k hk A x i j‖ ≤ B * τ⁻¹^30 * ε.val^η := by
  have h₁ := (tendsto_const_nhds (x := wave r hν hS ha hl hn hu hv ht he W Y k hk A ε x i j)).sub
    (stress_limit r hν hS ha hl hn hu hv ht he K hp hn' hl' hQ (hτ.trans_le hx) i j)
  have h₂ := ((widths_rate K.rate).const_add (ε.val^η)).const_mul (B * τ⁻¹^30)
  rw [add_zero] at h₂
  refine le_of_tendsto_of_tendsto h₁.norm h₂ ?_
  filter_upwards [widths_small K.rate (mul_pos K.room hτ)] with ε' h₃
  exact wave_far r hν hS ha hl hn hu hv ht he K hp hn' hl' hQ hτ hτ₁ hx hε h₃ i j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field
end
