module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Volume.Result

/-!
# The vector of a current limit above the plane

The smeared limit kernel is a functional of degree two on the windows
above the plane. The radial bands are finite dimensional, so a vector of
the band up to energy two reads all these windows.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify

open Critical NonGaussian Scaling Filter MeasureTheory Recovery QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.Field.CorrelationFunction
open Stress (magneticExtension magneticExtension_conformal magneticExtension_spin)
open Stress.Insertion.Radial (flow Band boundedOrbit UnitRadius)
open Stress.Shear.Positive (Magnetic)
open Stress.Shear.Net.Window (radial Exterior)
open Current.Lattice.Bound (IsLimit)
open Stress.Multiple.Expansion.Window (Block)
open scoped Topology RealInnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ} {α : ℕ → Spacing} {G : Mixed}

/-- Products of windows above the plane and outside the unit ball. -/
abbrev Aloft : Type := {a : Block // Exterior a ∧ ∀ i, Above (a.f i)}

/-- The radial vector of a finite combination. -/
def lifted (K : Kernel 2) (Δ : ℝ) : (Aloft →₀ ℝ) →ₗ[ℝ] Magnetic K Δ :=
  Finsupp.linearCombination ℝ fun a : Aloft => radial K Δ (a.val.invert Δ)

/-- The current at the origin against a finite combination. -/
def tested (G : Mixed) (i : Fin 3) : (Aloft →₀ ℝ) →ₗ[ℝ] ℝ :=
  Finsupp.linearCombination ℝ fun a : Aloft => smear G i a.val 0

theorem clear_zero {a : Block} (ha : Exterior a) : Clear a 0 :=
  ⟨ha.compact, ha.separate, fun j hj => by
    have h := ha.outer j 0 hj
    norm_num [radius] at h⟩

private theorem shrink_width : Tendsto (fun t : ℝ => t * (4 / 7)) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have h : Tendsto (fun t : ℝ => t * (4 / 7)) (𝓝 0) (𝓝 (0 * (4 / 7))) := by
      exact (continuous_id.mul continuous_const).tendsto 0
    rw [zero_mul] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_pos ht (by norm_num)

private theorem conclude {t A N D e ε ℓ : ℝ} (ht : 0 < t) (hD : D * e ≤ ε / 2)
    (h : (t * (4 / 7) / 48) ^ 2 * (ℓ - D * e) ≤ A * N + t ^ 2 / 7056 * (ε / 2)) :
    ℓ ≤ 7056 * A * t ^ (-(2 : ℝ)) * N + ε := by
  have hp : 0 < t ^ 2 / 7056 := by positivity
  have h₁ : (t * (4 / 7) / 48) ^ 2 = t ^ 2 / 7056 := by ring
  rw [h₁] at h
  have h₂ : t ^ 2 / 7056 * (ℓ - D * e - ε / 2) ≤ A * N := by linarith
  have h₃ : ℓ - D * e - ε / 2 ≤ A * N / (t ^ 2 / 7056) := by
    rw [le_div_iff₀ hp]
    linarith
  have h₄ : A * N / (t ^ 2 / 7056) = 7056 * A * t ^ (-(2 : ℝ)) * N := by
    rw [Real.rpow_neg ht.le, Real.rpow_two]
    field_simp
  linarith

/-- One constant bounds the degree of every limit of the bond. -/
theorem bond_degree (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hc : CubeRecovery ν S z μ) :
    ∃ C : ℝ, ∀ (α : ℕ → Spacing) (G : Mixed), Vanishing α → IsLimit ν z α G → ∀ i : Fin 3,
      HasDegree (lifted K Δ) (tested G i) 2 C := by
  obtain ⟨A, hA, hb⟩ := response_bound hν hS h.convergence.1 ht hc
  refine ⟨7056 * A, fun α G hα hG i f ε hε => Eventually.frequently ?_⟩
  let D := ∑ j ∈ f.support, |f j|
  have hD : 0 ≤ D := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let e := ε / (2 * (D + 1))
  have he : 0 < e := by positivity
  have hDe : D * e ≤ ε / 2 := by
    rw [show D * e = D / (D + 1) * (ε / 2) by simp only [e]; field_simp]
    exact mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
  have h₁ := shrink_width.eventually ((eventually_all_finset f.support).mpr fun j _ =>
    eventually_all.mpr fun i => (j.property.2 i).place Δ)
  have h₂ := shrink_width.eventually ((eventually_all_finset f.support).mpr fun j _ =>
    reading_near hν hS hG hα (clear_zero j.property.1) Δ i cubeCenter (half_pos he))
  filter_upwards [h₁, h₂, small_unit] with t h₁ h₂ hu
  have ht₀ : 0 < t := hu.1
  let ρ : Spacing := ⟨t * (4 / 7), mul_pos ht₀ (by norm_num)⟩
  let s : Spacing := ⟨(t * (4 / 7))⁻¹, inv_pos.mpr ρ.property⟩
  have hρ : 0 < ρ.val := ρ.property
  let β : ℕ → Spacing := fun k => ⟨(α k).val / ρ.val, div_pos (α k).property hρ⟩
  have hβ : Vanishing β := by
    change Tendsto (fun k => (α k).val / ρ.val) atTop (𝓝 0)
    simpa using Tendsto.div_const (show Tendsto (fun k => (α k).val) atTop (𝓝 0) from hα) ρ.val
  have hαβ (k : ℕ) : (α k).val = ρ.val * (β k).val := (mul_div_cancel₀ _ hρ.ne').symm
  have hup := combine_upper (I := f.support) (c := f)
    (a := fun j : Aloft => j.val.place Δ s cubeCenter) hS h.convergence
    fun j hj i => h₁ j hj i s rfl
  have hrd := combine_reads (I := f.support) (c := f) (a := fun j : Aloft => j.val) (ρ := ρ)
    (s := s) (r := ⟨t, ht₀⟩) hν hS h (fun j => j.property.1)
    (show t = 7 / 4 * (t * (4 / 7)) by ring) hu.2 rfl
  have hη : 0 < t ^ 2 / 7056 * (ε / 2) := by positivity
  have k₁ := (Ratio.tendsto_atBot_of_vanishing hβ).eventually (hb _ _ hup hrd _ hη)
  have k₂ := (eventually_all_finset f.support).mpr fun j hj =>
    reading_unit (A := fun k => {p | location (α k) p ∈ Metric.closedBall (ρ.val • cubeCenter) ρ.val})
      hν hS h hα hβ hαβ he (h₂ j hj) j.val.n
  have k₃ : ∀ᶠ k in atTop, (β k).val ≤ 1 / 48 := Tendsto.eventually_le_const (by norm_num) hβ
  obtain ⟨k, k₁, k₂, k₃⟩ := (k₁.and (k₂.and k₃)).exists
  have hl := combine_lower (I := f.support) (c := f) (d := fun j : Aloft => j.val) (s := s)
    (i := i) (e := e) (t := fun j => smear G i j.val 0) hS (hαβ k) rfl k₃
    (fun j => j.property.1.compact) k₂
  exact conclude ht₀ hDe (hl.trans (k₁ i))

/-- The vector of the band up to energy two for each component. -/
theorem exists_aloft (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hc : CubeRecovery ν S z μ) (hα : Vanishing α) (hG : IsLimit ν z α G) (i : Fin 3) :
    ∃ v ∈ Band (magneticExtension K) Δ 2, ∀ a : Aloft,
      ⟪v, radial K Δ (a.val.invert Δ)⟫ = smear G i a.val 0 := by
  have hk := magneticExtension_conformal hν hS h
  have hb := boundedOrbit hν hS h (fun n l x _ => congrFun (magneticExtension_spin K n l) x) hk
  obtain ⟨C, hC⟩ := bond_degree hν hS h ht hc
  obtain ⟨v, hv, he⟩ := (hC α G hα hG i).exists_vector hk hb zero_le_two
    (Stress.Fixed.Construction.Visible.Volume.finite hν hS h ht _)
  refine ⟨v, hv, fun a => ?_⟩
  have h₁ := he (.single a 1)
  rwa [lifted, tested, Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul,
    one_smul] at h₁

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify
end
