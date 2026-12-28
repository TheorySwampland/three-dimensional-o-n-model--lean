module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Spectrum.Projection
public import Mathlib.Topology.TietzeExtension

/-! # Restriction of continuous functional calculus to a closed spectral region -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Spectrum

open Critical NonGaussian MeasureTheory Filter
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open scoped Topology InnerProductSpace ComplexConjugate


namespace Region

variable {K H : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]


variable (ρ : C(K, ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)) {s : Set K} (hs : IsClosed s)

theorem extend_exists (hs : IsClosed s) (f : C(s, ℂ)) :
    ∃ g : C(K, ℂ), ∀ x : s, g x = f x := by
  obtain ⟨u, hu⟩ := ContinuousMap.exists_restrict_eq hs
    (⟨fun x => (f x).re, Complex.continuous_re.comp f.continuous⟩ : C(s, ℝ))
  obtain ⟨v, hv⟩ := ContinuousMap.exists_restrict_eq hs
    (⟨fun x => (f x).im, Complex.continuous_im.comp f.continuous⟩ : C(s, ℝ))
  refine ⟨⟨fun x => (u x : ℂ) + (v x : ℂ) * Complex.I, by fun_prop⟩, fun x => ?_⟩
  change (u x : ℂ) + (v x : ℂ) * Complex.I = f x
  rw [show u x = (f x).re from DFunLike.congr_fun hu x,
    show v x = (f x).im from DFunLike.congr_fun hv x, Complex.re_add_im]

def extend (hs : IsClosed s) (f : C(s, ℂ)) : C(K, ℂ) := (extend_exists hs f).choose

theorem extend_apply (f : C(s, ℂ)) (x : s) : extend hs f x = f x :=
  (extend_exists hs f).choose_spec x

theorem extend_eq {f : C(s, ℂ)} {g : C(K, ℂ)} (h : ∀ x : s, g x = f x) :
    ρ (extend hs f) * P ρ s = ρ g * P ρ s := by
  apply congr
  intro z hz
  exact (extend_apply hs f ⟨z,hz⟩).trans (h ⟨z,hz⟩).symm

def restrict (hs : IsClosed s) : Cone.Rep s H where
  toFun f := ρ (extend hs f) * P ρ s
  map_zero' := by
    rw [extend_eq ρ hs (g := 0) (fun _ => rfl), map_zero, zero_mul]
  map_smul' c f := by
    rw [extend_eq ρ hs (g := c • extend hs f) (by
      intro z
      simp only [ContinuousMap.smul_apply, extend_apply]), map_smul, smul_mul_assoc]
    rfl
  map_add' f g := by
    rw [extend_eq ρ hs (g := extend hs f + extend hs g) (by
      intro z
      simp only [ContinuousMap.add_apply, extend_apply]), map_add, add_mul]
  map_mul' f g := by
    rw [extend_eq ρ hs (g := extend hs f * extend hs g) (by
      intro z
      simp only [ContinuousMap.mul_apply, extend_apply]), map_mul]
    rw [mul_assoc _ (P ρ s), ← mul_assoc (P ρ s), commute, mul_assoc _ (P ρ s),
      mul_P, mul_assoc]
  map_star' f := by
    rw [extend_eq ρ hs (g := star (extend hs f)) (by
      intro z
      simp only [ContinuousMap.star_apply, extend_apply]), map_star, star_mul, star_P,
      ← map_star, commute]

theorem restrict_eq {f : C(s, ℂ)} {g : C(K, ℂ)} (h : ∀ x : s, g x = f x) :
    restrict ρ hs f = ρ g * P ρ s := extend_eq ρ hs h

theorem restrict_one : restrict ρ hs 1 = P ρ s := by
  rw [restrict_eq ρ hs (g := 1) (fun _ => rfl), map_one, one_mul]

end Region

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Spectrum
end
