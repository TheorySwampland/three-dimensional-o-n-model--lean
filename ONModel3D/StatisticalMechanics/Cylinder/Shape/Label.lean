module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Phase
import Mathlib.Tactic

/-! Canonical representatives of the temporal and spatial frequencies in the half-open fundamental box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape

open MeasureTheory Filter
open scoped Topology ComplexConjugate

variable {N L : ℕ+} {β ρ m δ t : ℝ} {r : ℕ} {k : Frequency}
variable [NeZero r]

def represent (L : ℕ+) (r : ℕ) [NeZero r] (x : Box L r) : Frequency :=
  (-(-x.1).valMinAbs, Copy.rep ((finTwoArrowEquiv (ZMod L.val)).symm x.2))

theorem fundamental_represent (x : Box L r) : fundamental L r (represent L r x) := by
  refine ⟨?_,Copy.admissible_rep _⟩
  have h₁ := (ZMod.valMinAbs_mem_Ioc (-x.1)).1
  have h₂ := (ZMod.valMinAbs_mem_Ioc (-x.1)).2
  change -(↑(r * L.val) : ℤ) ≤ 2 * -(-x.1).valMinAbs ∧
    2 * -(-x.1).valMinAbs < ↑(r * L.val)
  omega

theorem residue_represent (x : Box L r) : residue L r (represent L r x) = x := by
  refine Prod.ext (by simp [residue, represent]) ?_
  let e := finTwoArrowEquiv (ZMod L.val)
  change e (Copy.reduce L (Copy.rep (e.symm x.2))) = x.2
  rw [Copy.reduce_rep, e.apply_symm_apply]

theorem represent_residue (hk : fundamental L r k) : represent L r (residue L r k) = k := by
  refine Prod.ext ?_ ?_
  · refine neg_eq_iff_eq_neg.mpr ((ZMod.valMinAbs_spec _ _).mpr ⟨?_,?_⟩)
    · exact (Int.cast_neg _).symm
    have h₁ := hk.1.1
    have h₂ := hk.1.2
    rw [Set.mem_Ioc]
    omega
  let e := finTwoArrowEquiv (ZMod L.val)
  change Copy.rep (e.symm (e (Copy.reduce L k.2))) = k.2
  rw [e.symm_apply_apply, Copy.rep_reduce hk.2]

theorem fundamental_zero (L : ℕ+) (r : ℕ) [NeZero r] : fundamental L r 0 := by
  refine ⟨by simp [NeZero.pos r],?_⟩
  rintro _ h i
  cases h
  simp [L.pos]

def fundamentalEquiv (L : ℕ+) (r : ℕ) [NeZero r] :
    Box L r ≃ {k : Frequency // fundamental L r k} where
  toFun x := ⟨represent L r x, fundamental_represent x⟩
  invFun k := residue L r k.val
  left_inv := residue_represent
  right_inv k := Subtype.ext (represent_residue k.property)

theorem represent_injective (L : ℕ+) (r : ℕ) [NeZero r] :
    Function.Injective (represent L r) :=
  Function.LeftInverse.injective (g := residue L r) residue_represent

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
end
