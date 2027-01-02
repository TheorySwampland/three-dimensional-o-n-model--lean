module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Spin.Stable
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Spin.Ladder
import Mathlib.Tactic.Linarith

/-! A rotation-stable subspace containing a nonzero Casimir coefficient also contains both real components of a highest frequency. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Frequency

open StressTensor.Unitarity
open Ward.Spin (Stable casimir casimir_apply sector mem_sector maximum symmetric)
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : Angular E) {t s : ℝ} {x y : E}

variable {W : Submodule ℝ E} (h : Stable A W)

def restrict : Angular W where
  X := A.X.restrict fun _ hx => (h _ hx).1
  Y := A.Y.restrict fun _ hx => (h _ hx).2.1
  Z := A.Z.restrict fun _ hx => (h _ hx).2.2
  XY u := Subtype.ext (A.XY u.val)
  YZ u := Subtype.ext (A.YZ u.val)
  ZX u := Subtype.ext (A.ZX u.val)
  skewX u v := A.skewX u.val v.val
  skewY u v := A.skewY u.val v.val
  skewZ u v := A.skewZ u.val v.val

structure TopPair (t : ℝ) (x y : E) : Prop where
  left : A.X x = t • y
  right : A.X y = -(t • x)

include h in
theorem peak [FiniteDimensional ℝ E] (hs : 0 < s) (hx : x ∈ W)
    (hn : x ≠ 0) (he : A.C x = (s*(s+1)) • x) :
    ∃ u ∈ W, ∃ v ∈ W, u ≠ 0 ∧ TopPair A s u v := by
  let B := restrict A h
  let w : W := ⟨x,hx⟩
  have hw : w ≠ 0 := fun hz => hn (congrArg Subtype.val hz)
  have hz : w ∈ sector B (s*(s+1)) := (mem_sector B).mpr (Subtype.ext he)
  obtain ⟨u,hu,he,hβ,_⟩ := maximum B hz hw
  have hp : 0 < s+‖B.X u‖+1 := by linarith only [hs,norm_nonneg (B.X u)]
  have hf : (s-‖B.X u‖)*(s+‖B.X u‖+1) = 0 := by linarith only [hβ]
  rw [← sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_right hp.ne')] at he
  refine ⟨u.val,u.property,(s⁻¹ • B.X u).val,(s⁻¹ • B.X u).property,?_,?_⟩
  · exact norm_ne_zero_iff.mp (show ‖u.val‖ ≠ 0 from ne_of_eq_of_ne hu one_ne_zero)
  constructor
  · exact congrArg Subtype.val (smul_inv_smul₀ hs.ne' (B.X u)).symm
  · have hh : B.X (s⁻¹ • B.X u) = -(s • u) := by
      rw [map_smul,he,neg_smul,smul_neg,smul_smul,sq,inv_mul_cancel_left₀ hs.ne']
    exact congrArg Subtype.val hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Frequency
end
