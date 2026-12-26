module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Gram.Price
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Gram.Eight
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Gram.Six
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Gram.Forward
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Gram.Backward

/-! Two-sided relative error for the eight-spin factor of the
intermediate Gram matrix. All subwords use the same field unit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Gram

open Scaling Scaling.Collision QFTInfra.Foundation

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ α : ℝ}
  {P Q T U : Point 2 × Point 2} {a b' c K L R : ℝ}

theorem nonneg (h : Quad.Data ν S z μ Δ α) {p n : List (Point 2)}
    (hi : (p ++ n).Nodup) : 0 ≤ physical ν z p n :=
  Cloud.joint_nonneg h.toRegular h.grid hi.disjoint

theorem g_nonneg (h : Quad.Data ν S z μ Δ α) {x y : Point 2} (hi : x ≠ y) :
    0 ≤ g (physical ν z) x y :=
  nonneg h (p := [x]) (n := [y]) (by simp [hi])

theorem f_nonneg (h : Quad.Data ν S z μ Δ α) (hi : [P.1,P.2,Q.1,Q.2].Nodup) :
    0 ≤ f (physical ν z) P Q :=
  nonneg h (p := [P.1,P.2]) (n := [Q.1,Q.2]) hi

private theorem signs (h : Quad.Data ν S z μ Δ α) (hi : Distinct P Q T U) :
    Signs (physical ν z) P T U := by
  simp only [Distinct,List.nodup_cons,List.mem_cons,List.not_mem_nil] at hi
  constructor
  · apply f_nonneg h
    simp
    grind
  · intro i h'
    apply f_nonneg h
    simp at h' ⊢
    grind
  · intro i h'
    apply g_nonneg h
    simp at h'
    grind
  · intro i h'
    apply g_nonneg h
    simp at h'
    grind

private theorem moves (h : Quad.Data ν S z μ Δ α) (hi : Distinct P Q T U) :
    Moves (physical ν z) P Q T U := by
  refine ⟨up h hi, remove h ?_, fun i h' => remove h ?_⟩
  all_goals simp [Distinct] at *; grind only

theorem compare (h : Quad.Data ν S z μ Δ α) (hi : Distinct P Q T U)
    (hp : Price a b' c K L R) (hc : Costs (physical ν z) P Q T U a b' c K L R) :
    a * |b (physical ν z) P Q T U - f (physical ν z) P T * f (physical ν z) Q U| ≤
      8*K*b'*L*R := by
  have hu := upper_error hp (signs h hi) (moves h hi) hc.toUpperCost
  have hl := lower_error hp hc (down h hi) (f_nonneg h (by simp [Distinct] at hi ⊢; grind only))
  have hx : a * (f (physical ν z) P T * f (physical ν z) Q U - b (physical ν z) P Q T U)
      ≤ 8*K*b'*L*R := by
    apply hl
    intro v hv i hi'
    have hi6 : [P.1,P.2,i,Q.1,Q.2,v].Nodup := by simp [Distinct] at *; grind only
    refine ⟨f_nonneg h ?_, nonneg h (p := [P.1,P.2,i]) (n := [Q.1,Q.2,v]) hi6,
      rearrange h hi6⟩
    simp at hi6 ⊢
    grind only
  rw [← abs_of_pos hp.near,← abs_mul,abs_le]
  exact ⟨by linarith only [hx],hu⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Gram
