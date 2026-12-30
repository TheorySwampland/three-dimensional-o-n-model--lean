module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Reflect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Physical.Jump
import Mathlib.Tactic.Ring

/-! The increment of the pair function on the third axis is the reflected
pairing of the difference sum of a covariant tensor on the time axis. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field

open Critical NonGaussian MeasureTheory Filter QFTInfra.Foundation Stress
open Selection.Letter.Packet.Field.Plane (zeroMirror)
open Stress.Shear.Net (Space)
open Stress.Shear.Net.Law (motion)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair (sign)
open Report
open scoped Topology InnerProductSpace Matrix

variable {Q : FieldLaw 2} {F : Point 2 → Fin 3 → Fin 3 → Space Q}

/-- The two sides of a pairing may be exchanged. -/
theorem Covariant.exchange (hF : Covariant Q F) (ξ : Point 2) (i j k l : Fin 3) :
    ⟪F 0 i j,F ξ k l⟫_ℝ = ⟪F 0 k l,F ξ i j⟫_ℝ := by
  have hO : (-1 : Tensor)ᵀ * (-1) = 1 := by simp
  have h (ξ : Point 2) (i j : Fin 3) := hF.turn (-1) hO ξ i j
  simp only [Parity.rotate_neg] at h
  rw [real_inner_comm,hF.pair hF ξ 0,zero_sub,
    ← LinearIsometry.inner_map_map (Lp.compMeasurePreservingₗᵢ ℝ (motion 0 (-1) hO) (hF.turns _ hO)),h,h,
    Matrix.mulVec_zero,Matrix.neg_mulVec,Matrix.one_mulVec,neg_neg]

private theorem axis_eq (i : Fin 3) : Critical.Rotation.axis i = (Pi.single i 1 : Point 2) := by
  funext l
  simp [Critical.Rotation.axis,Pi.single_apply]

private theorem sign_swap (a : Fin 3) : timeSign a = sign (Equiv.swap 0 2 a) := by
  fin_cases a <;> simp [timeSign,sign,Equiv.swap_apply_def]

private theorem separation (ρ α β : ℝ) (a b : Fin 3) :
    axisSwap *ᵥ ((Pi.single 0 ρ - β • Pi.single b 1) - timeFlip *ᵥ (Pi.single 0 ρ - α • Pi.single a 1)) =
      (Pi.single 2 (2*ρ) + sign (Equiv.swap 0 2 a) • (α • Critical.Rotation.axis (Equiv.swap 0 2 a)) -
        β • Critical.Rotation.axis (Equiv.swap 0 2 b) : Point 2) := by
  rw [timeFlip_point,axis_eq,axis_eq]
  funext l
  rw [Pi.sub_apply,Pi.add_apply]
  fin_cases a <;> fin_cases b <;> fin_cases l <;>
    simp [axisSwap,Matrix.mulVec,dotProduct,Fin.sum_univ_three,Collision.Mirror.point_apply,sign,
      Equiv.swap_apply_def,Pi.single_apply] <;> ring

private theorem reflected_term (hF : Covariant Q F)
    (hθ : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure) (ρ α β : ℝ) (j a b : Fin 3) :
    ⟪Lp.compMeasurePreservingₗᵢ ℝ zeroMirror hθ (F (Pi.single 0 ρ - α • Pi.single a 1) a (Equiv.swap 0 2 j)),
      F (Pi.single 0 ρ - β • Pi.single b 1) b (Equiv.swap 0 2 j)⟫_ℝ =
      sign (Equiv.swap 0 2 a) * sign j * ⟪F 0 (Equiv.swap 0 2 b) j,
        F (Pi.single 2 (2*ρ) + sign (Equiv.swap 0 2 a) • (α • Critical.Rotation.axis (Equiv.swap 0 2 a)) -
          β • Critical.Rotation.axis (Equiv.swap 0 2 b)) (Equiv.swap 0 2 a) j⟫_ℝ := by
  rw [hF.flip hθ,real_inner_smul_left,hF.pair hF,
    ← LinearIsometry.inner_map_map (Lp.compMeasurePreservingₗᵢ ℝ (motion 0 axisSwap axisSwap_orthogonal)
      (hF.turns _ axisSwap_orthogonal)),hF.turn,hF.turn,rotate_swap,rotate_swap,Matrix.mulVec_zero,
    separation,hF.exchange,sign_swap,sign_swap,Equiv.swap_apply_self]

/-- The sum of the differences along the coordinate axes. -/
@[expose] def jumps (F : Point 2 → Fin 3 → Fin 3 → Space Q) (x : Point 2) (j : Fin 3) (h : ℝ) : Space Q :=
  ∑ a, (F (x - h • Pi.single a 1) a j - F x a j)

theorem Covariant.jumps_sq (hF : Covariant Q F)
    (hθ : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure) (ρ h : ℝ) (j : Fin 3) :
    let z : Point 2 := Pi.single 2 (2*ρ)
    let G (i l : Fin 3) (x : Point 2) := ⟪F 0 i j,F x l j⟫_ℝ
    let D := jumps F (Pi.single 0 ρ) (Equiv.swap 0 2 j) h
    ⟪Lp.compMeasurePreservingₗᵢ ℝ zeroMirror hθ D,D⟫_ℝ = ∑ i, ∑ l, sign l * sign j *
      (G i l (z + sign l • (h • Critical.Rotation.axis l) - h • Critical.Rotation.axis i) -
        G i l (z + sign l • (h • Critical.Rotation.axis l)) -
        G i l (z - h • Critical.Rotation.axis i) + G i l z) := by
  intro z G D
  have key (α β : ℝ) (a b : Fin 3) := reflected_term hF hθ ρ α β j a b
  have z₀ (x q : Point 2) : x - (0:ℝ) • q = x := by rw [zero_smul,sub_zero]
  have z₁ (c : ℝ) (x q : Point 2) : x + c • ((0:ℝ) • q) = x := by rw [zero_smul,smul_zero,add_zero]
  let T (i l : Fin 3) := sign l * sign j *
      (G i l (z + sign l • (h • Critical.Rotation.axis l) - h • Critical.Rotation.axis i) -
        G i l (z + sign l • (h • Critical.Rotation.axis l)) -
        G i l (z - h • Critical.Rotation.axis i) + G i l z)
  have hsum : ∑ i, ∑ l, T i l = ∑ b, ∑ a, T (Equiv.swap 0 2 b) (Equiv.swap 0 2 a) := by
    rw [← Equiv.sum_comp (Equiv.swap (0 : Fin 3) 2)]
    exact Finset.sum_congr rfl fun b _ => (Equiv.sum_comp (Equiv.swap (0 : Fin 3) 2) _).symm
  change _ = ∑ i, ∑ l, T i l
  rw [hsum]
  simp only [D,jumps,map_sum,map_sub,sum_inner,inner_sum,inner_sub_left,inner_sub_right]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have c₁ := key h h a b
  have c₂ := key h 0 a b
  have c₃ := key 0 h a b
  have c₄ := key 0 0 a b
  simp only [z₀,z₁] at c₁ c₂ c₃ c₄
  rw [c₁,c₂,c₃,c₄]
  simp only [T,G,z]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field
end
