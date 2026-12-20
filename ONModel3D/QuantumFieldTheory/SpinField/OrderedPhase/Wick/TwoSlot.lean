module

public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Constructions

/-! Hold all but two distinct slots of a multilinear form fixed.
The order of the updates determines the displayed arguments only. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick

open Function

variable {E : Type} [AddCommGroup E] [Module ℝ E] {n : ℕ} {i j : Fin n}

def twoSlot (F : (Fin n → E) →ₘₗ[ℝ] ℝ) (hij : i ≠ j) (f : Fin n → E) :
    E →ₗ[ℝ] E →ₗ[ℝ] ℝ where
  toFun u := F.toLinearMap (update f i u) j
  map_add' u v := by
    apply LinearMap.ext
    intro w
    simp only [MultilinearMap.toLinearMap_apply,LinearMap.add_apply,update_comm hij,
      MultilinearMap.map_update_add]
  map_smul' c u := by
    apply LinearMap.ext
    intro w
    simp only [MultilinearMap.toLinearMap_apply,LinearMap.smul_apply,update_comm hij,
      MultilinearMap.map_update_smul,RingHom.id_apply]

theorem twoSlot_apply (F : (Fin n → E) →ₘₗ[ℝ] ℝ) (hij : i ≠ j) (f : Fin n → E) (u v : E) :
    twoSlot F hij f u v = F (update (update f i u) j v) := rfl

theorem twoSlot_swap (F : (Fin n → E) →ₘₗ[ℝ] ℝ) (hij : i ≠ j) (f : Fin n → E) (u v : E) :
    twoSlot F hij f u v = twoSlot F hij.symm f v u :=
  congrArg F (update_comm hij u v f)

theorem continuous_twoSlot [TopologicalSpace E] {F : (Fin n → E) →ₘₗ[ℝ] ℝ}
    (hF : Continuous F) (hij : i ≠ j) (f : Fin n → E) :
    Continuous (fun p : E × E => twoSlot F hij f p.1 p.2) :=
  hF.comp (((continuous_const (y := f)).update i continuous_fst).update j continuous_snd)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick
end
