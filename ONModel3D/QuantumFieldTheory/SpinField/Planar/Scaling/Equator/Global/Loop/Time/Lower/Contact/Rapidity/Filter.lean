module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Spectrum.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Spectrum.Joint
import Mathlib.Analysis.Fourier.AddCircle

/-! Continuous filters of a shared lattice direction are determined by its integer translations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Sharp.Rapidity

open MeasureTheory Metric Set
open Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Rotation
open scoped CStarAlgebra

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {ν : Grid.Law} {t : Fin 3} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {L : Spectrum.Layer ν t H}
    {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K]

def liftSite (J : Spectrum.Joint L K) (u : Site) (f : C(ℝ, ℂ)) : C(K, ℂ) :=
  ⟨fun z => f (J.chi u z).re, f.continuous.comp (Complex.continuous_re.comp (J.chi u).continuous)⟩

/-- A continuous filter of the real part of the character for one step along the selected axis. -/
def lift (J : Spectrum.Joint L K) (k : Fin 3) (f : C(ℝ, ℂ)) : C(K, ℂ) :=
  liftSite J (Spectrum.along k 1) f

private def circleAt (J : Spectrum.Joint L K) (u : Site) (z : K) : Circle :=
  ⟨J.chi u z, mem_sphere_zero_iff_norm.mpr (J.chi_norm u z)⟩

private def character (J : Spectrum.Joint L K) (z : K) : Site →+ Additive Circle where
  toFun u := Additive.ofMul (circleAt J u z)
  map_zero' := Circle.ext (J.chi_zero z)
  map_add' u v := Circle.ext (J.chi_add u v z)

private def circleHome : AddCircle (1 : ℝ) ≃ₜ Circle :=
  AddCircle.homeomorphCircle one_ne_zero

private def angle (J : Spectrum.Joint L K) (u : Site) : C(K, AddCircle (1 : ℝ)) where
  toFun z := circleHome.symm (circleAt J u z)
  continuous_toFun := circleHome.symm.continuous.comp
    ((J.chi u).continuous.subtype_mk (fun z => mem_sphere_zero_iff_norm.mpr (J.chi_norm u z)))

private theorem toCircle_angle (J : Spectrum.Joint L K) (u : Site) (z : K) :
    (angle J u z).toCircle = circleAt J u z := by
  rw [← AddCircle.homeomorphCircle_apply (one_ne_zero : (1 : ℝ) ≠ 0)]
  exact circleHome.apply_symm_apply _

private theorem fourier_angle (J : Spectrum.Joint L K) (u : Site) (j : ℤ) :
    (fourier (T := (1 : ℝ)) j).comp (angle J u) = J.chi (j • u) := by
  apply ContinuousMap.ext
  intro z
  rw [ContinuousMap.comp_apply, fourier_apply, AddCircle.toCircle_zsmul, toCircle_angle]
  have h := map_zsmul (character J z) j u
  change circleAt J (j • u) z = (circleAt J u z)^j at h
  exact congrArg (fun a : Circle => (a : ℂ)) h.symm

private def onCircle (f : C(ℝ, ℂ)) : C(AddCircle (1 : ℝ), ℂ) :=
  ⟨fun a => f (circleHome a : ℂ).re,
    f.continuous.comp (Complex.continuous_re.comp
      ((continuous_subtypeVal : Continuous (fun a : Circle => (a : ℂ))).comp circleHome.continuous))⟩

private theorem onCircle_angle (J : Spectrum.Joint L K) (u : Site) (f : C(ℝ, ℂ)) :
    (onCircle f).comp (angle J u) = liftSite J u f := by
  apply ContinuousMap.ext
  intro z
  change f (circleHome (circleHome.symm (circleAt J u z)) : ℂ).re = f (J.chi u z).re
  rw [circleHome.apply_symm_apply]
  rfl

private def evaluateFilter (J : Spectrum.Joint L K) (u : Site) (x y : H) :
    C(AddCircle (1 : ℝ), ℂ) →L[ℂ] ℂ where
  toFun f := inner ℂ x (J.rep (f.comp (angle J u)) y)
  map_add' f g := by
    have he : (f+g).comp (angle J u) = f.comp (angle J u) + g.comp (angle J u) :=
      ContinuousMap.ext fun _ => rfl
    rw [he, map_add, add_apply, inner_add_right]
  map_smul' c f := by
    have he : (c • f).comp (angle J u) = c • f.comp (angle J u) :=
      ContinuousMap.ext fun _ => rfl
    rw [he, map_smul, smul_apply, inner_smul_right]
    rfl
  cont := (innerSL ℂ x).continuous.comp ((ContinuousLinearMap.apply ℂ H y).continuous.comp
    ((map_continuous J.rep).comp (ContinuousMap.continuous_precomp (angle J u))))

variable {t' : Fin 3} {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
    {L' : Spectrum.Layer ν t' H'} {K' : Type*} [TopologicalSpace K'] [CompactSpace K'] [T2Space K']
    [MeasurableSpace K'] [BorelSpace K']

private theorem filter_compare (J : Spectrum.Joint L K) (J' : Spectrum.Joint L' K')
    (u u' : Site) (x y : H) (x' y' : H')
    (h : ∀ j : ℤ, inner ℂ x (L.U (j • u) y) = inner ℂ x' (L'.U (j • u') y'))
    (f : C(ℝ, ℂ)) :
    inner ℂ x (J.rep (liftSite J u f) y) = inner ℂ x' (J'.rep (liftSite J' u' f) y') := by
  have hd : Dense (Submodule.span ℂ (range (fourier (T := (1 : ℝ)))) : Set C(AddCircle (1 : ℝ), ℂ)) :=
    Submodule.dense_iff_topologicalClosure_eq_top.mpr span_fourier_closure_eq_top
  have he : evaluateFilter J u x y = evaluateFilter J' u' x' y' := by
    apply ContinuousLinearMap.ext_on hd
    rintro _ ⟨j, rfl⟩
    change inner ℂ x (J.rep ((fourier j).comp (angle J u)) y) =
      inner ℂ x' (J'.rep ((fourier j).comp (angle J' u')) y')
    rw [fourier_angle, fourier_angle, J.shift, J'.shift]
    exact h j
  have ht := DFunLike.congr_fun he (onCircle f)
  change inner ℂ x (J.rep ((onCircle f).comp (angle J u)) y) =
    inner ℂ x' (J'.rep ((onCircle f).comp (angle J' u')) y') at ht
  rw [onCircle_angle, onCircle_angle] at ht
  exact ht

private theorem along_multiple (k : Fin 3) (j : ℤ) :
    j • Spectrum.along k 1 = Spectrum.along k j := by
  funext i
  by_cases hi : i = k <;> simp [Spectrum.along, hi]

theorem filter_eq (J : Spectrum.Joint L K) (J' : Spectrum.Joint L' K') (k : Fin 3)
    (x y : H) (x' y' : H')
    (h : ∀ j : ℤ, inner ℂ x (L.U (Spectrum.along k j) y) =
      inner ℂ x' (L'.U (Spectrum.along k j) y')) (f : C(ℝ, ℂ)) :
    inner ℂ x (J.rep (lift J k f) y) = inner ℂ x' (J'.rep (lift J' k f) y') := by
  apply filter_compare J J' (Spectrum.along k 1) (Spectrum.along k 1) x y x' y' _ f
  intro j
  simpa only [along_multiple] using h j

theorem filter_neg (J : Spectrum.Joint L K) (J' : Spectrum.Joint L' K') (k : Fin 3)
    (x y : H) (x' y' : H')
    (h : ∀ j : ℤ, inner ℂ x (L.U (Spectrum.along k j) y) =
      inner ℂ x' (L'.U (Spectrum.along k (-j)) y')) (f : C(ℝ, ℂ)) :
    inner ℂ x (J.rep (lift J k f) y) = inner ℂ x' (J'.rep (lift J' k f) y') := by
  have hc : liftSite J' (-Spectrum.along k 1) f = lift J' k f := by
    apply ContinuousMap.ext
    intro z
    change f (J'.chi (-Spectrum.along k 1) z).re = f (J'.chi (Spectrum.along k 1) z).re
    rw [J'.chi_neg, Complex.conj_re]
  rw [← hc]
  apply filter_compare J J' (Spectrum.along k 1) (-Spectrum.along k 1) x y x' y' _ f
  intro j
  have he : j • (-Spectrum.along k 1) = Spectrum.along k (-j) := by
    rw [smul_neg, ← neg_smul, along_multiple]
  rw [he, along_multiple]
  exact h j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Sharp.Rapidity
end
