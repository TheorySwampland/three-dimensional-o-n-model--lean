module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Reading.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Cell.Local
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Exterior digit readings pulled back to a coupling remain in the
physical exterior record and preserve the strong approximation. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Pull

open Filter MeasureTheory StatisticalMechanics
open Scaling.Equator.Plane (measurable_word place word)
open UniqueCFT.Entropy (readPattern)
open scoped RealInnerProductSpace Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ}
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {π : Ξ → SpinConfiguration 2}

private theorem measurable_value (r : Reading) : Measurable r.value := by
  have hp : Measurable (readPattern r.s) := Measurable.of_eval fun _ => measurable_pi_apply _
  exact (measurable_of_countable r.f).comp (hp.comp measurable_word)

private theorem memLp_value (r : Reading) : MemLp r.value 2 ν.toMeasure :=
  MemLp.of_bound (measurable_value r).aestronglyMeasurable 1
    (.of_forall fun σ => (Real.norm_eq_abs (r.value σ)).trans_le (r.le_one _))

private def pull (hp : MeasurePreserving π ρ ν.toMeasure) (r : Reading) : Lp ℝ 2 ρ :=
  Lp.compMeasurePreservingₗᵢ ℝ π hp ((memLp_value r).toLp r.value)

private theorem pull_ae (hp : MeasurePreserving π ρ ν.toMeasure) (r : Reading) :
    ⇑(pull hp r) =ᵐ[ρ] r.value ∘ π :=
  (Lp.coeFn_compMeasurePreserving _ hp).trans
    (hp.quasiMeasurePreserving.ae_eq_comp (memLp_value r).coeFn_toLp)

private theorem pull_mem (hp : MeasurePreserving π ρ ν.toMeasure) (r : Reading)
    (X : Set Site) (hx : ∀ b ∈ r.s, place b.1 ∈ X) :
    pull hp r ∈ lpMeas ℝ ℝ ((Cell.information X).comap π) 2 ρ := by
  have hm : Measurable[Cell.information X] r.value := by
    apply Cell.measurable_local (measurable_value r)
    intro σ τ h
    apply congrArg r.f
    funext b
    change Scaling.Equator.Plane.digit b.val.2 (σ (place b.val.1)) =
      Scaling.Equator.Plane.digit b.val.2 (τ (place b.val.1))
    rw [h _ (hx _ b.property)]
  exact mem_lpMeas_iff_aestronglyMeasurable.mpr
    ⟨r.value ∘ π, (hm.comp (comap_measurable π)).stronglyMeasurable, pull_ae hp r⟩

private theorem distance_sq {u v : Lp ℝ 2 ρ} {f g : Ξ → ℝ}
    (hf : ⇑u =ᵐ[ρ] f) (hg : ⇑v =ᵐ[ρ] g) :
    dist u v ^ 2 = ∫ ξ, (f ξ - g ξ) ^ 2 ∂ρ := by
  rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub u v, hf, hg] with ξ h h₁ h₂
  simp only [h, Pi.sub_apply, h₁, h₂, Real.inner_apply, sq]

private theorem distance_pull (hp : MeasurePreserving π ρ ν.toMeasure) (r t : Reading) :
    dist (pull hp r) (pull hp t) = ‖r.lattice ν - t.lattice ν‖ := by
  have he : dist (pull hp r) (pull hp t) ^ 2 = ‖r.lattice ν - t.lattice ν‖ ^ 2 := by
    rw [distance_sq (pull_ae hp r) (pull_ae hp t), Reading.norm_sub_lattice_sq]
    have hm : Measurable (fun σ => (r.value σ - t.value σ) ^ 2) :=
      ((measurable_value r).sub (measurable_value t)).pow_const 2
    rw [← hp.map_eq]
    exact (integral_map (μ := ρ) hp.measurable.aemeasurable hm.aestronglyMeasurable).symm
  simpa only [Real.sqrt_sq dist_nonneg, Real.sqrt_sq (norm_nonneg _)] using congrArg Real.sqrt he

/-- A strong limit of readings approximated by exterior digit tables
lies in the strong limit of the pulled back exterior subspaces. -/
theorem exists_approximation (h : Lp ℝ 2 ρ) (r t : ℕ → Reading) (U : Ultrafilter ℕ)
    (π : ℕ → Ξ → SpinConfiguration 2) (hπ : ∀ i, MeasurePreserving (π i) ρ ν.toMeasure)
    (A : ℕ → Finset UniqueCFT.Entropy.Sweep.Site) (X : ℕ → Set Site)
    (hX : ∀ i j, j ∉ A i → place j ∈ X i)
    (hs : ∀ᶠ i in U, ∀ b ∈ (t i).s, b.1 ∉ A i)
    (ht : Tendsto (fun i => ‖(r i).lattice ν - (t i).lattice ν‖) U (𝓝 0))
    (hr : Tendsto (fun i => ∫ ξ, ((r i).value (π i ξ) - h ξ) ^ 2 ∂ρ) U (𝓝 0)) :
    ∃ y : ℕ → Lp ℝ 2 ρ,
      (∀ i, y i ∈ lpMeas ℝ ℝ ((Cell.information (X i)).comap (π i)) 2 ρ) ∧
      Tendsto y U (𝓝 h) := by
  classical
  let u (i : ℕ) := pull (hπ i) (r i)
  let v (i : ℕ) := pull (hπ i) (t i)
  let y (i : ℕ) := if ∀ b ∈ (t i).s, b.1 ∉ A i then v i else 0
  refine ⟨y, fun i => ?_, ?_⟩
  · by_cases hi : ∀ b ∈ (t i).s, b.1 ∉ A i
    · simpa only [y, ite_eq_left hi, v] using
        pull_mem (hπ i) (t i) (X i) (fun b hb => hX i b.1 (hi b hb))
    · simpa only [y, ite_eq_right hi] using
        Submodule.zero_mem (lpMeas ℝ ℝ ((Cell.information (X i)).comap (π i)) 2 ρ)
  · have hu₂ : Tendsto (fun i => dist (u i) h ^ 2) U (𝓝 0) :=
      hr.congr fun i => (distance_sq (pull_ae (hπ i) (r i)) EventuallyEq.rfl).symm
    have hu : Tendsto (fun i => dist (u i) h) U (𝓝 0) := by
      simpa only [Real.sqrt_zero, Real.sqrt_sq dist_nonneg] using hu₂.sqrt
    have hv : Tendsto (fun i => dist (v i) (u i)) U (𝓝 0) := ht.congr fun i => by
      change ‖(r i).lattice ν - (t i).lattice ν‖ =
        dist (pull (hπ i) (t i)) (pull (hπ i) (r i))
      rw [dist_comm, distance_pull]
    have hsum := hv.add hu
    rw [zero_add] at hsum
    have hlim : Tendsto v U (𝓝 h) := tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun _ => dist_nonneg) (fun i => dist_triangle (v i) (u i) h) hsum)
    exact hlim.congr' (hs.mono fun _ hi => (ite_eq_left hi).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Pull
end
