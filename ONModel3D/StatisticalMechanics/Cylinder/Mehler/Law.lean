module

public import ONModel3D.StatisticalMechanics.Cylinder.Mehler.Joint
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Mesh.Gaussian
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Normal.Density
import Mathlib.Tactic

/-! The periodic pair is Gaussian. It is obtained from independent first-layer and bridge variables by a linear shear. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Mehler

open Finset Filter MeasureTheory ProbabilityTheory FixedCenter
open scoped Topology Matrix NNReal Real

variable {I : Type} [Fintype I] {u v t : ℝ}

abbrev Pair (I : Type) := (I → ℝ) × (I → ℝ)

abbrev source (I : Type) [Fintype I] (u v : ℝ) : Measure (Pair I) :=
  (Four.Mesh.step I (variance u v)).prod (Four.Mesh.step I (bridge u v))

def shear (I : Type) (u v : ℝ) : Pair I →L[ℝ] Pair I :=
  (ContinuousLinearMap.fst ℝ _ _).prod
    (slope u v • ContinuousLinearMap.fst ℝ _ _ + ContinuousLinearMap.snd ℝ _ _)

omit [Fintype I] in
theorem shear_apply (u v : ℝ) (p : Pair I) :
    shear I u v p = (p.1, slope u v • p.1 + p.2) := rfl

theorem shear_volume (I : Type) [Fintype I] (u v : ℝ) :
    MeasurePreserving (shear I u v) (volume.prod volume) (volume.prod volume) :=
  (MeasurePreserving.id volume).skew_product (g := fun x y => slope u v • x + y)
    (by unfold Function.uncurry; fun_prop)
    (ae_of_all _ fun x => (measurePreserving_add_left volume (slope u v • x)).map_eq)

theorem law_volume (I : Type) [Fintype I] (hu : u ∈ Set.Ioo (0 : ℝ) 1)
    (hv : v ∈ Set.Ioo (0 : ℝ) 1) :
    law I u v = (volume.prod volume).withDensity (fun p =>
      ENNReal.ofReal (pdf (variance u v) 0 p.1 *
        pdf (bridge u v) (slope u v • p.1) p.2)) := by
  have hs := (stationary I).continuous.measurable.ennreal_ofReal
  have hh : Measurable (fun p : Pair I =>
      ENNReal.ofReal (pdf 1 0 p.1) * ENNReal.ofReal (pdf 1 0 p.2)) :=
    (hs.comp measurable_fst).mul (hs.comp measurable_snd)
  rw [law, (stationary I).measure, prod_withDensity hs hs,
    ← withDensity_mul _ hh (continuous_joint u v).measurable.ennreal_ofReal]
  congr 1
  funext p
  rw [Pi.mul_apply, ← joint_density hu hv, ENNReal.ofReal_mul (pdf_pos one_pos _ _).le,
    ENNReal.ofReal_mul (pdf_pos one_pos _ _).le, mul_assoc]

theorem shear_preserving (I : Type) [Fintype I] (hu : u ∈ Set.Ioo (0 : ℝ) 1)
    (hv : v ∈ Set.Ioo (0 : ℝ) 1) :
    MeasurePreserving (shear I u v) (source I u v) (law I u v) := by
  have ha := pdf_density (variance_pos hu hv) (0 : I → ℝ)
  have hb := pdf_density (bridge_pos hu hv) (0 : I → ℝ)
  have h (s : ℝ) (x y : I → ℝ) : pdf s x (x + y) = pdf s 0 y := by
    simp [pdf, gaussianPDFReal]
  have hs : source I u v = (volume.prod volume).withDensity (fun p =>
      ENNReal.ofReal (pdf (variance u v) 0 p.1) * ENNReal.ofReal (pdf (bridge u v) 0 p.2)) := by
    rw [← prod_withDensity ha.continuous.measurable.ennreal_ofReal
      hb.continuous.measurable.ennreal_ofReal, ← ha.measure, ← hb.measure]
    rfl
  rw [hs, law_volume I hu hv]
  refine Four.Normal.preserving_density (shear_volume I u v) ?_ fun p => ?_
  · unfold pdf gaussianPDFReal
    fun_prop
  · rw [shear_apply]
    simp only [h, ENNReal.ofReal_mul (pdf_pos (variance_pos hu hv) _ _).le]

theorem gaussian (I : Type) [Fintype I] (hu : u ∈ Set.Ioo (0 : ℝ) 1)
    (hv : v ∈ Set.Ioo (0 : ℝ) 1) : IsGaussian (law I u v) := by
  have := Four.Mesh.gaussian_step I (variance u v)
  have := Four.Mesh.gaussian_step I (bridge u v)
  rw [← (shear_preserving I hu hv).map_eq]
  infer_instance

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Mehler
end
