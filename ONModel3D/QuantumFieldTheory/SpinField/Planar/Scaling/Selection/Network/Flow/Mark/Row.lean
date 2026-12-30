module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Reduction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Probe
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The geometric template bounds make every output row and each of the two normalizing probes admissible exterior forms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark

open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open scoped Classical

variable {κ J : Type} [Fintype κ] [CommRing J] [Algebra ℝ J]

variable {F : Frame κ}

theorem clear_center {p : Pattern} {A : ℝ} {τ : Spacing}
    (hc : p.Clear A τ) (ha : 0 < A) :
    Function.Injective fun i => ((p.at τ Frame.unit).2 i).center := by
  intro i j he
  change (0 : Point 2) + (1:ℝ) • p.point i = 0 + (1:ℝ) • p.point j at he
  rw [one_smul,one_smul,zero_add,zero_add] at he
  by_contra hn
  have h := hc i j hn
  rw [he,sub_self,show radius (0 : Point 2) = 0 by simp [radius]] at h
  exact (mul_pos two_pos (mul_pos ha τ.property)).not_gt h

omit [Fintype κ] in
theorem exterior_top (hf : Fit F) (i : Fin F.ends.count) :
    Exterior (F.topWord i Frame.unit.2) := by
  refine ⟨F.topWord_plain _ _,clear_center (hf.outer i) hf.pos,fun j => ?_⟩
  change (0 : Point 2) + (1:ℝ) • (F.ends.outer i).point j ≠ 0
  rw [one_smul,zero_add]
  intro hz
  have h := (hf.high i j).1
  rw [hz,show radius (0 : Point 2) = 0 by simp [radius]] at h
  exact two_pos.not_gt h

omit [Fintype κ] in
theorem exterior_probe (F : Frame κ) (k : ℕ) (i : Fin 2) :
    Exterior (Slot.Room.far F k i) := by
  refine ⟨fun _ => rfl,fun j j' _ => Subsingleton.elim (α := Fin 1) j j',fun _ h => ?_⟩
  change (Pi.single 0 (F.ratio.val^k) : Point 2) = 0 at h
  have h' := congrFun h 0
  rw [Pi.single_eq_same,Pi.zero_apply] at h'
  exact (pow_ne_zero _ F.ratio.property.ne') h'

omit [Fintype κ] in
theorem row_mem (L : Space J →ₗ[J] J) (hf : Fit F) (i : κ) :
    row F L i ∈ outside L := by
  unfold row
  refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
  exact Submodule.subset_span ⟨_,exterior_top hf j,rfl⟩

theorem panel_radial (L : Space J →ₗ[J] J) (hf : Fit F) (D : Module.End J (κ → J))
    (hd : ∀ y, gram F L (D y) = y) : Radial L F.ratio (panel F L D hd) := by
  refine ⟨rfl,fun i => ?_⟩
  have he : (panel F L D hd).detector i =
      ∑ j, D (Pi.single j 1) i • row F L j := by
    apply LinearMap.ext
    intro x
    change D (top F L x) i = _
    rw [apply_vector,Finset.sum_apply,LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun j _ => mul_comm (row F L j x) (D (Pi.single j 1) i)
  rw [he]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (row_mem L hf j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark
end
