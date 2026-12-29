module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Isometry.Whole.Flip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Step
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Axis
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ReflectShift
import Mathlib.Tactic.FinCases

/-! Spatial lattice flips preserve the critical law and give involutive
unitaries on the true time-zero Hilbert space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Symmetry

open MeasureTheory StatisticalMechanics CenterPlane
open NonGaussian (betaChi)
open QFTInfra.LatticeMaximalCorrelation (signedPermutation axisReflection)
open Light.Plane (Whole)

namespace Flip

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem preserving (f : Flip) (hν : IsFreeBoundaryState betaChi ν) :
    MeasurePreserving (fun σ : SpinConfiguration 2 => σ ∘ f.lattice) ν.toMeasure ν.toMeasure := by
  have hg := (NonGaussian.Threshold.reflected hν).1
  cases f
  · have he : (Flip.swap.lattice : Site → Site) =
        signedPermutation (Equiv.swap (1:Fin 3) 2) (fun _ => 1) := by
      funext x i
      fin_cases i
      · change x 0 = 1 * x (Equiv.swap (1:Fin 3) 2 0)
        rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide),one_mul]
      · change x 2 = 1 * x (Equiv.swap (1:Fin 3) 2 1)
        rw [Equiv.swap_apply_left,one_mul]
      · change x 1 = 1 * x (Equiv.swap (1:Fin 3) 2 2)
        rw [Equiv.swap_apply_right,one_mul]
    rw [he]
    exact hg.cubic _ _ fun _ => Or.inl rfl
  · have he : (Flip.reflect.lattice : Site → Site) = axisReflection 2 0 := by
      funext x i
      fin_cases i
      · change x 0 = Function.update x 2 (0-x 2) 0
        rw [Function.update_of_ne (by decide : (0:Fin 3) ≠ 2)]
      · change x 1 = Function.update x 2 (0-x 2) 1
        rw [Function.update_of_ne (by decide : (1:Fin 3) ≠ 2)]
      · change -x 2 = Function.update x 2 (0-x 2) 2
        rw [Function.update_self,zero_sub]
    rw [he]
    exact Critical.HasCubicSymmetry.axis hg.cubic hg.stationary 2 0

def ambient (f : Flip) (hν : IsFreeBoundaryState betaChi ν) :
    Lp ℂ 2 ν.toMeasure →ₗᵢ[ℂ] Lp ℂ 2 ν.toMeasure :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (f.preserving hν)

theorem ambient_ae (f : Flip) (hν : IsFreeBoundaryState betaChi ν) (x : Lp ℂ 2 ν.toMeasure) :
    ⇑(f.ambient hν x) =ᵐ[ν.toMeasure] fun σ => x (σ ∘ f.lattice) :=
  Lp.coeFn_compMeasurePreserving x (f.preserving hν)

theorem ambient_twice (f : Flip) (hν : IsFreeBoundaryState betaChi ν) (x : Lp ℂ 2 ν.toMeasure) :
    f.ambient hν (f.ambient hν x) = x := by
  apply Lp.ext
  refine (f.ambient_ae hν _).trans (((f.preserving hν).quasiMeasurePreserving.ae_eq_comp
    (f.ambient_ae hν x)).trans (.of_forall fun σ => ?_))
  exact congrArg x (funext fun j => congrArg σ (f.lattice_twice j))

theorem ambient_mem (f : Flip) (hν : IsFreeBoundaryState betaChi ν) (x : Whole ν) :
    f.ambient hν x.val ∈ lpMeas ℂ ℂ Recovery.Plane.face 2 ν.toMeasure := by
  obtain ⟨g,hg,hx⟩ := mem_lpMeas_iff_aestronglyMeasurable.mp x.property
  have hp := f.preserving hν
  have hm : Measurable[Recovery.Plane.face] (fun σ : SpinConfiguration 2 => g (σ ∘ f.lattice)) := by
    apply measurable_observed ((hg.measurable.mono Recovery.Plane.face_le le_rfl).comp hp.measurable)
    intro σ τ hστ
    exact dependsOn_of_observed hg.measurable fun j hj => hστ _ ((f.lattice_time j).trans hj)
  exact mem_lpMeas_iff_aestronglyMeasurable.mpr ⟨_,hm.stronglyMeasurable,
    (f.ambient_ae hν x.val).trans (hp.quasiMeasurePreserving.ae_eq_comp hx)⟩

def onWhole (f : Flip) (hν : IsFreeBoundaryState betaChi ν) : Whole ν →ₗᵢ[ℂ] Whole ν where
  toFun x := ⟨f.ambient hν x.val,f.ambient_mem hν x⟩
  map_add' x y := Subtype.ext ((f.ambient hν).map_add x.val y.val)
  map_smul' c x := Subtype.ext ((f.ambient hν).map_smul c x.val)
  norm_map' x := (f.ambient hν).norm_map x.val

def unitary (f : Flip) (hν : IsFreeBoundaryState betaChi ν) : Whole ν ≃ₗᵢ[ℂ] Whole ν :=
  LinearIsometryEquiv.ofSurjective (f.onWhole hν) fun x =>
    ⟨f.onWhole hν x,Subtype.ext (f.ambient_twice hν x.val)⟩

theorem unitary_ae (f : Flip) (hν : IsFreeBoundaryState betaChi ν) (x : Whole ν) :
    ⇑(f.unitary hν x).val =ᵐ[ν.toMeasure] fun σ => x.val (σ ∘ f.lattice) :=
  f.ambient_ae hν x.val

theorem twice (f : Flip) (hν : IsFreeBoundaryState betaChi ν) (x : Whole ν) :
    f.unitary hν (f.unitary hν x) = x := Subtype.ext (f.ambient_twice hν x.val)

end Flip
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Symmetry
end
