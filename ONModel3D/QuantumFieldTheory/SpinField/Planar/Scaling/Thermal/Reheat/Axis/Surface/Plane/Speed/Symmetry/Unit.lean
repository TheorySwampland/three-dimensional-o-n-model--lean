module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Isometry.Whole.Flip
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ReflectShift
import Mathlib.Tactic.FinCases

/-! The spatial involutions are realized by vacuum-preserving
unitaries on each thermal plane, and commute with its transfer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Symmetry

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane.Bridge (Config)
open Length (Band)
open scoped Topology InnerProductSpace

open Lower.Symmetry (Flip)

open CenterPlane
open QFTInfra.LatticeMaximalCorrelation (signedPermutation axisReflection)

theorem preserving (f : Flip) (β : Band) :
    MeasurePreserving (fun σ : SpinConfiguration 2 => σ ∘ f.lattice) (XY.freeState β).toMeasure (XY.freeState β).toMeasure := by
  have hg := (Length.input β).reflected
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

def ambient (f : Flip) (β : Band) :
    Lp ℂ 2 (XY.freeState β).toMeasure →ₗᵢ[ℂ] Lp ℂ 2 (XY.freeState β).toMeasure :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (preserving f β)

theorem ambient_ae (f : Flip) (β : Band) (x : Lp ℂ 2 (XY.freeState β).toMeasure) :
    ⇑(ambient f β x) =ᵐ[(XY.freeState β).toMeasure] fun σ => x (σ ∘ f.lattice) :=
  Lp.coeFn_compMeasurePreserving x (preserving f β)

theorem ambient_twice (f : Flip) (β : Band) (x : Lp ℂ 2 (XY.freeState β).toMeasure) :
    ambient f β (ambient f β x) = x := by
  apply Lp.ext
  refine (ambient_ae f β _).trans (((preserving f β).quasiMeasurePreserving.ae_eq_comp
    (ambient_ae f β x)).trans (.of_forall fun σ => ?_))
  exact congrArg x (funext fun j => congrArg σ (f.lattice_twice j))

theorem ambient_mem (f : Flip) (β : Band) (x : Whole β) :
    ambient f β x.val ∈ lpMeas ℂ ℂ Recovery.Plane.face 2 (XY.freeState β).toMeasure := by
  obtain ⟨g,hg,hx⟩ := mem_lpMeas_iff_aestronglyMeasurable.mp x.property
  have hp := preserving f β
  have hm : Measurable[Recovery.Plane.face] (fun σ : SpinConfiguration 2 => g (σ ∘ f.lattice)) := by
    apply measurable_observed ((hg.measurable.mono Recovery.Plane.face_le le_rfl).comp hp.measurable)
    intro σ τ hστ
    exact dependsOn_of_observed hg.measurable fun j hj => hστ _ ((f.lattice_time j).trans hj)
  exact mem_lpMeas_iff_aestronglyMeasurable.mpr ⟨_,hm.stronglyMeasurable,
    (ambient_ae f β x.val).trans (hp.quasiMeasurePreserving.ae_eq_comp hx)⟩

def onWhole (f : Flip) (β : Band) : Whole β →ₗᵢ[ℂ] Whole β where
  toFun x := ⟨ambient f β x.val,ambient_mem f β x⟩
  map_add' x y := Subtype.ext ((ambient f β).map_add x.val y.val)
  map_smul' c x := Subtype.ext ((ambient f β).map_smul c x.val)
  norm_map' x := (ambient f β).norm_map x.val

def unitary (f : Flip) (β : Band) : Whole β ≃ₗᵢ[ℂ] Whole β :=
  LinearIsometryEquiv.ofSurjective (onWhole f β) fun x =>
    ⟨onWhole f β x,Subtype.ext (ambient_twice f β x.val)⟩

theorem unitary_ae (f : Flip) (β : Band) (x : Whole β) :
    ⇑(unitary f β x).val =ᵐ[(XY.freeState β).toMeasure] fun σ => x.val (σ ∘ f.lattice) :=
  ambient_ae f β x.val

theorem twice (f : Flip) (β : Band) (x : Whole β) :
    unitary f β (unitary f β x) = x := Subtype.ext (ambient_twice f β x.val)

theorem fixed (f : Flip) (β : Band) :
    unitary f β (UniqueCFT.Entropy.Planar.vacuum Recovery.Plane.face (XY.freeState β).toMeasure) =
      UniqueCFT.Entropy.Planar.vacuum Recovery.Plane.face (XY.freeState β).toMeasure := by
  let Ω := UniqueCFT.Entropy.Planar.vacuum Recovery.Plane.face (XY.freeState β).toMeasure
  have hΩ := UniqueCFT.Entropy.Planar.vacuum_ae Recovery.Plane.face (XY.freeState β).toMeasure
  apply Subtype.ext
  apply Lp.ext
  exact (unitary_ae f β Ω).trans
    (((preserving f β).quasiMeasurePreserving.ae_eq_comp hΩ).trans hΩ.symm)

private theorem ambient_time (f : Flip) (β : Band)
    (m : ℤ) (v : Lp ℂ 2 (XY.freeState β).toMeasure) :
    ambient f β (timeTranslate β m v) = timeTranslate β m (ambient f β v) := by
  have hs := shift_preserves β (Pi.single 0 m)
  have hf := preserving f β
  apply Lp.ext
  calc
    _ =ᵐ[(XY.freeState β).toMeasure] fun σ => v (shift (Pi.single 0 m) (σ ∘ f.lattice)) :=
      (ambient_ae f β _).trans (hf.quasiMeasurePreserving.ae_eq_comp (timeTranslate_ae β m v))
    _ =ᵐ[(XY.freeState β).toMeasure] fun σ => v (shift (Pi.single 0 m) σ ∘ f.lattice) :=
      .of_forall fun σ => congrArg v (funext fun j => congrArg σ (f.lattice_shift m j))
    _ =ᵐ[(XY.freeState β).toMeasure] _ :=
      ((timeTranslate_ae β m (ambient f β v)).trans
        (hs.quasiMeasurePreserving.ae_eq_comp (ambient_ae f β v))).symm

private theorem project_ambient (f : Flip) (β : Band)
    (v : Lp ℂ 2 (XY.freeState β).toMeasure) :
    unitary f β ((lpMeas ℂ ℂ Recovery.Plane.face 2 (XY.freeState β).toMeasure).orthogonalProjectionOnto v) =
      (lpMeas ℂ ℂ Recovery.Plane.face 2 (XY.freeState β).toMeasure).orthogonalProjectionOnto
        (ambient f β v) := by
  apply ext_inner_left ℂ
  intro x
  obtain ⟨y,rfl⟩ := (unitary f β).surjective x
  rw [(unitary f β).inner_map_map,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  change inner ℂ y.val v = inner ℂ (ambient f β y.val) (ambient f β v)
  exact ((ambient f β).inner_map_map _ _).symm

theorem forward_commute (f : Flip) (β : Band) (x : Whole β) :
    unitary f β (forward β x) = forward β (unitary f β x) := by
  rw [forward_apply,forward_apply,project_ambient,ambient_time]
  rfl

theorem commute (f : Flip) (β : Band) (x : Whole β) :
    unitary f β (step β x) = step β (unitary f β x) := by
  change unitary f β (forward β (forward β x)) = forward β (forward β (unitary f β x))
  rw [forward_commute,forward_commute]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Symmetry
end
