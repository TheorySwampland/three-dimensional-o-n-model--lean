module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Column

/-! The same-temperature input with the actual starting dipoles.
The higher classes are specified by their two finite component
expansions and the fixed-order tests. All polynomial bounds, point
limits, and integrated covariance identities are derived here. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat

open Critical Collision Filter NonGaussian
open Infrared (Dipole Cubic)
open Reheat (profile)
open scoped Topology

/-- The starting class is fixed by the field law. Only the higher
arities used by the one-sided bootstrap have to be supplied. -/
def classes (P : FieldLaw 2) (H A : Dipole) (r : Spacing)
    (F : ℕ → ℝ → Set ℝ) : ℕ → ℝ → Set ℝ
  | 0 => base P H A r
  | j+1 => F j

/-- The remaining finite-order hypotheses for a chosen exponent of
the nearest-point factors. -/
def Tests (ν : State) (t : ℝ) (ℓ : ℕ → ℕ) (P : FieldLaw 2) (H A : Dipole)
    (r : Spacing) (Δ : ℝ) : Prop :=
  ∃ F : ℕ → ℝ → Set ℝ, (∀ j, Columns P Δ (F j)) ∧
    ∀ j, ∀ δ : ℝ, 0 < δ → FixedOrder ν t ℓ (classes P H A r F) j δ

variable {ν : State} {S : LatticeFamily} {p : RealTest} {t : ℝ}
    {ℓ : ℕ → ℕ} {P Q : FieldLaw 2} {H A : Dipole} {r η Δ : ℝ}

/-- No assumption on the polynomial order of the initial costs. The
single exponent two here is the inverse-mean cost paid by every
higher class. -/
theorem source_of_tests (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (h : HeatedLimit ν S p (Unit.T ν) t ℓ Q P) (hT : Tendsto (Unit.T ν) atTop atTop)
    (ht : 0 ≤ t) (hz : Tendsto (fun i => rate betaChi (Unit.T ν) m (ℓ i) t) atTop (𝓝 0))
    (hg : Reheat.Strict (profile P) η) (hH : H.Inside) (hH' : H.Admissible)
    (hi : Disjoint (tsupport ⇑H.1) (tsupport ⇑H.2)) (hA : A.Outside)
    (ha : Separated A) (hr : 0 < r) (hΔ : 0 < Δ) (he : 3/2-η ≤ 2*Δ)
    (hf : Tests ν t ℓ P H A ⟨r,hr⟩ Δ) :
    Source ν t ℓ P (profile P) H A r := by
  obtain ⟨F,hF,hf⟩ := hf
  obtain ⟨C,hC,hc⟩ := pairCost_of_strict hg (Reheat.kernel_radial hν hS hp h hT ht hz) hΔ he
  refine source_of_heated (i := 0) (M := 2) (F := classes P H A ⟨r,hr⟩ F)
    hν hS hp h hT ht hz hg.relative hH hH' hi hA ha hr
    (Eventually.of_forall fun _ => Set.Subset.rfl) ?_ hf
  rintro (_|j)
  · exact (base_power hν hS hp h hT ht hz hg hH hi hA ha ⟨r,hr⟩).mono (by linarith [hg.gap])
  exact (hF j).coarse hν hS hp h hT ht hg.relative hC.le hc

/-- The dyadic upper bound in the mass contradiction, with a loss of
one sixteenth of a power in dimension three. -/
theorem Tests.dyadic (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (h : HeatedLimit ν S p (Unit.T ν) t ℓ Q P) (hT : Tendsto (Unit.T ν) atTop atTop)
    (ht : 0 ≤ t) (hz : Tendsto (fun i => rate betaChi (Unit.T ν) m (ℓ i) t) atTop (𝓝 0))
    (hg : Reheat.Strict (profile P) η) (hH : H.Inside) (hH' : H.Admissible)
    (hi : Disjoint (tsupport ⇑H.1) (tsupport ⇑H.2)) (hA : A.Outside)
    (ha : Separated A) (hr : 0 < r) (hΔ : 0 < Δ) (he : 3/2-η ≤ 2*Δ)
    (hf : Tests ν t ℓ P H A ⟨r,hr⟩ Δ) {R : ℝ} (hR : 0 < R) :
    ∃ C > (0 : ℝ), ∀ᶠ j : ℕ in atTop,
      Infrared.covariance P (profile P) H A r ((2:ℝ)^j * R) ≤
        C * ((2:ℝ)^j * R) ^ (-(47:ℝ)/16) :=
  (source_of_tests hν hS hp h hT ht hz hg hH hH' hi hA ha hr hΔ he hf).dyadic
    hg.relative ha hr hR

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat
