module

public import ONModel3D.StatisticalMechanics.Cylinder.Restriction.Invariant
import Mathlib.Tactic

/-! An embedding of a stabilizer representation splits by orthogonal
projection. The projection also fixes the image of any other
intertwiner from the same representation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Restriction

open scoped InnerProductSpace

open Representation

variable {N d : ℕ+} {R : Action N d} {V : Type} [AddCommGroup V] [Module ℂ V]
  {S : Representation ℂ (H N) V}

def restrict (R : Action N d) : Representation ℂ (H N) (Carrier d) := R.comp (H N).subtype

theorem restrict_apply (R : Action N d) (g : H N) (x : Carrier d) :
    restrict R g x = R g.val x := rfl

variable {f : IntertwiningMap S (restrict R)}

theorem invariant_range (f : IntertwiningMap S (restrict R)) :
    Invariant R (LinearMap.range f.toLinearMap) :=
  fun u _ hx => (IntertwiningMap.range _ _ f).apply_mem_toSubmodule u hx

def retract (hf : Function.Injective f) : Carrier d →ₗ[ℂ] V :=
  (LinearEquiv.ofInjective f.toLinearMap hf).symm.toLinearMap.comp
    f.toLinearMap.range.orthogonalProjectionOnto.toLinearMap

theorem apply_retract (hf : Function.Injective f) (x : Carrier d) :
    f (retract hf x) = f.toLinearMap.range.starProjection x :=
  LinearEquiv.ofInjective_symm_apply f.toLinearMap (h := hf) _

theorem retract_apply (hf : Function.Injective f) (x : V) :
    retract hf (f x) = x :=
  hf ((apply_retract hf _).trans (Submodule.starProjection_eq_self_iff.mpr ⟨x,rfl⟩))

def projection (hR : IsType R) (hf : Function.Injective f) :
    IntertwiningMap (restrict R) S :=
  (retract hf).intertwiningMap_of_isIntertwiningMap _ _ fun u x => by
    apply hf
    rw [apply_retract, f.isIntertwining, apply_retract]
    exact LinearMap.congr_fun ((invariant_range f).central hR u) x

theorem map_range (hR : IsType R) (hf : Function.Injective f)
    (g : IntertwiningMap S (restrict R)) (x : V) : g x ∈ f.toLinearMap.range := by
  let A := g.comp (projection hR hf)
  have ha : Central R A.toLinearMap := fun u => A.isIntertwining' u
  have hx := (invariant_range f).preserved hR ha (show f x ∈ f.toLinearMap.range from ⟨x,rfl⟩)
  change g (retract hf (f x)) ∈ f.toLinearMap.range at hx
  rwa [retract_apply] at hx

theorem recover (hR : IsType R) (hf : Function.Injective f)
    (g : IntertwiningMap S (restrict R)) (x : V) :
    f (projection hR hf (g x)) = g x :=
  (apply_retract hf _).trans (Submodule.starProjection_eq_self_iff.mpr (map_range hR hf g x))

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Restriction
end
