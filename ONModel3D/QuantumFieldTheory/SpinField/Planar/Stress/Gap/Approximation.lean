module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Uniform

/-!
# Compact approximation by lattice templates

At each fixed complexity the exterior labels range over finite sets.
Uniform approximation by a split on the compact configuration band
therefore reduces to convergence along arbitrary moving configurations.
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

variable {m J : ℕ} {d t : ℝ}

def steps (t : ℝ) (n : ℕ) : ℕ+ :=
  ⟨max 1 ⌊t * n⌋₊, Nat.zero_lt_one.trans_le (le_max_left _ _)⟩

theorem steps_grow (ht : 0 < t) : Tendsto (steps t) atTop atTop := by
  refine tendsto_atTop.mpr fun r => ?_
  filter_upwards [(fraction_grows tendsto_id ht).eventually (eventually_ge_atTop r.val)] with n hn
  exact hn.trans (le_max_right _ _)

theorem tendsto_spread (ht : 0 < t) :
    Tendsto (fun n => (spread (mesh n) (steps t n)).val) atTop (𝓝 t) := by
  have he : Tendsto (fun n : ℕ => (⌊t * n⌋₊ : ℝ) / n) atTop (𝓝 t) :=
    (tendsto_nat_floor_mul_div_atTop ht.le).comp tendsto_natCast_atTop_atTop
  refine he.congr' ?_
  filter_upwards [(fraction_grows tendsto_id ht).eventually (eventually_ge_atTop 1),
    eventually_gt_atTop 0] with n hn hn'
  change 1 ≤ ⌊t * (n : ℝ)⌋₊ at hn
  simp only [spread, steps, max_eq_right hn, mesh_val hn', div_eq_inv_mul]
  rfl

/-- A moving test for uniform approximation on an arbitrary sequence
of meshes. The approximating function may depend on the limiting points. -/
theorem compact_approximation {F : ℕ → (Fin m → Site) → ℝ} {f g : Config 2 m → ℝ}
    (hc : ∀ y ∈ band m J, ContinuousAt g y)
    (hd : ∀ y ∈ band m J, |f y - g y| < d)
    (hf : ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → ∀ y ∈ band m J,
      ∀ x : ℕ → Fin m → Site, Tendsto (fun j => position (mesh (n (φ j))) ∘ x j) atTop (𝓝 y) →
        Tendsto (fun j => F (φ j) (x j)) atTop (𝓝 (f y))) :
    ∀ᶠ j in atTop, ∀ x : Fin m → Site, position (mesh (n j)) ∘ x ∈ band m J →
      |F j x - g (position (mesh (n j)) ∘ x)| ≤ d := by
  by_contra! h
  have hb (k : ℕ) : ∃ j, k ≤ j ∧ ∃ x : Fin m → Site, position (mesh (n j)) ∘ x ∈ band m J ∧
      d < |F j x - g (position (mesh (n j)) ∘ x)| := by
    obtain ⟨j, hj, hk⟩ := (h.and_eventually (eventually_ge_atTop k)).exists
    exact ⟨j, hk, hj⟩
  choose i hi x hx he using hb
  have hs : Tendsto i atTop atTop := tendsto_atTop_mono hi tendsto_id
  obtain ⟨y, hy, φ, hφ, hl⟩ := (band_compact m J).tendsto_subseq hx
  have hw := hf (i ∘ φ) (hs.comp hφ.tendsto_atTop) y hy (x ∘ φ) hl
  obtain ⟨j, hj⟩ := ((hw.sub ((hc y hy).tendsto.comp hl)).abs.eventually_le_const (hd y hy)).exists
  exact (he (φ j)).not_ge hj

theorem Approximates.mono {a d' : ℝ} {j J' : ℕ} {X : Observable}
    (h : Approximates ν z G c a J j X d) (hJ : J' ≤ J) (hd : d ≤ d') :
    Approximates ν z G c a J' j X d' :=
  fun m hm l x hx => (h m (hm.trans hJ) l x (band_mono hJ hx)).trans hd


end Gap

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end
