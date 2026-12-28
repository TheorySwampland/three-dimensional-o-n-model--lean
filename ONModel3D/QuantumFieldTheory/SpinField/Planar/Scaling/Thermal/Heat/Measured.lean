module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Start
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Factors
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Cut

/-! The heat test required by the mass contradiction follows from a
single hierarchy indexed by the local ball size, leg count and
separation exponent. For all sufficiently large fixed inner radii
the original two-dipole test belongs to that hierarchy. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat

open Critical Collision Filter NonGaussian
open Infrared (Dipole Cubic)
open Reheat (profile)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {T : ℕ → ℝ} {t : ℝ}
    {ℓ : ℕ → ℕ} {P Q : FieldLaw 2} {H A : Dipole}

theorem base_subset (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (h : HeatedLimit ν S p T t ℓ Q P) (hT : Tendsto T atTop atTop)
    (ht : 0 ≤ t) (hz : Tendsto (fun i => rate betaChi T m (ℓ i) t) atTop (𝓝 0))
    (hg : Relative (profile P)) (hH : H.Inside) (hi : Separated H) (hA : A.Outside)
    (ha : Separated A) :
    ∀ᶠ r : ℝ in atTop, ∀ hr : 0 < r, ∃ N : ℕ, ∀ᶠ s : ℝ in atTop, ∀ Δ : ℝ,
      base P H A ⟨r,hr⟩ s ⊆ localClass P Δ N s := by
  have hb := (Reheat.eventually_band hT ht h.strict.tendsto_atTop).mono fun _ h' =>
    Length.in_band h'
  have hd := Reheat.kernel_radial hν hS hp h hT ht hz
  filter_upwards [Kernel.placement hH hi hA ha] with r hr' hr
  obtain ⟨N,hn⟩ := hr' hr
  refine ⟨N,?_⟩
  filter_upwards [hn,eventually_ge_atTop r] with s hs hrs Δ v hv
  obtain ⟨hs',γ,u,hu,rfl⟩ := hv
  obtain ⟨hw,hf⟩ := hs hs' γ u hu
  have hu' := Kernel.injective (r := ⟨r,hr⟩) (s := ⟨s,hs'⟩) hH hi.apart hA ha hrs γ u hu
  rw [Kernel.normalized_first hν hS hp (vanishing_reciprocal h.strict h.pos) hb h.heated hd hg hu' hw]
  exact hf P Δ

/-- Add the required starting class by restriction. The higher-order
word used by the quadratic coefficient keeps the original index, now
shifted by one. -/
theorem tests_of_subset {r : Spacing} {Δ : ℝ} {N : ℕ}
    (hb : ∀ᶠ s in atTop, base P H A r s ⊆ localClass P Δ N s)
    (hf : ∀ i, ∀ δ : ℝ, 0 < δ → FixedOrder ν t ℓ (localClass P Δ) i δ) :
    Tests ν t ℓ P H A r Δ := by
  refine ⟨localClass P Δ, localClass_columns P Δ, fun i δ hδ => ?_⟩
  obtain ⟨k,hk⟩ : ∃ k : ℕ, ∀ᶠ s in atTop,
      classes P H A r (localClass P Δ) i s ⊆ localClass P Δ k s := by
    cases i with
    | zero => exact ⟨N,hb⟩
    | succ j => exact ⟨j,Eventually.of_forall fun _ => Set.Subset.rfl⟩
  obtain ⟨j,Y,B,α,D,K,hy,hα,hK,h⟩ := hf k δ hδ
  refine ⟨j+1,Y,B,α,D,K,hy,hα,hK,?_⟩
  filter_upwards [h,hk] with s hs ht
  obtain ⟨X,p,v,ready,hv,hc,ht'⟩ := hs
  exact ⟨X,p,v,ready,ht.trans hv,hc,ht'⟩

/-- The same exponent and the same collection of local tests work
for every admissible pair of dipole windows. -/
theorem measured {η Δ : ℝ} (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (h : HeatedLimit ν S p T t ℓ Q P) (hT : Tendsto T atTop atTop)
    (ht : 0 ≤ t) (hz : Tendsto (fun i => rate betaChi T m (ℓ i) t) atTop (𝓝 0))
    (hg : Reheat.Strict (profile P) η) (hΔ : 0 < Δ) (he : 3/2-η ≤ 2*Δ)
    (hf : ∀ i, ∀ δ : ℝ, 0 < δ → FixedOrder ν t ℓ (localClass P Δ) i δ)
    (hH : H.Inside) (hi : Separated H) (hA : A.Outside) (ha : Separated A) :
    ∀ᶠ r : ℝ in atTop, ∃ (hr : 0 < r) (D : ℝ),
      0 < D ∧ 3/2-η ≤ 2*D ∧ Tests ν t ℓ P H A ⟨r,hr⟩ D := by
  filter_upwards [base_subset hν hS hp h hT ht hz hg.relative hH hi hA ha,
    eventually_gt_atTop 0] with r hb hr
  obtain ⟨N,hN⟩ := hb hr
  exact ⟨hr,Δ,hΔ,he,tests_of_subset (N := N) (hN.mono fun _ hs => hs Δ) hf⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat
