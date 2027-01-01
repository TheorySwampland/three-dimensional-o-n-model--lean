module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Remote

/-! Sum every outward crown against the measured template to recover the far propagator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density

open QFTInfra.Foundation (Point)
open scoped Matrix Classical

namespace Annulus

variable {κ J : Type} [Fintype κ] [CommRing J] [Algebra ℝ J]
    {F : Frame κ} {N : Tuning κ} {Z₀ Z : Family → J} {I : Family → Point 2 → J}
    {q e m : J} {D P : Matrix κ κ J}
    {v : κ → J} {A : Hulled → κ → J}
    {t : Hulled} {m : J} {f : Fin F.ends.count → J}

variable (h : ∀ k l n, Z (F.bridge k l (n+1)) =
      Z (join (F.lowWord l) (F.crown k (socket F l,n))))

include h in
theorem mode_crown (v : κ → J) (n : ℕ) :
    v ᵥ* bridgeMatrix F Z (n+1) =
      outputRow F (fun k => v ⬝ᵥ crown F Z (socket F k) n) := by
  funext i
  change ∑ j, v j * bridgeMatrix F Z (n+1) j i =
    ∑ k, F.ends.right i k • ∑ j, v j * crown F Z (socket F k) n j
  simp only [bridgeMatrix,Matrix.of_apply,Fintype.sum_prod_type,Finset.mul_sum,
    crown,h,Finset.smul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [mul_comm (F.ends.left j l),mul_smul,mul_smul_comm,mul_smul_comm,mul_smul_comm]
  rfl

include h in
theorem Kernel.outgoing (hp : Kernel F Z 1 D P)
    (ha : ∀ k i, Sums (fun n => crown F Z (socket F k) n i)
      (A (socket F k) i)) (v : κ → J) :
    v ᵥ* P = outputRow F (fun k => v ⬝ᵥ A (socket F k)) ᵥ* D := by
  funext i
  have h₁ : Sums (fun n => (v ᵥ* mode F Z 1 D n) i) ((v ᵥ* P) i) :=
    Sums.dual (a := fun n j => mode F Z 1 D n j i) (b := fun j => P j i)
      (fun j => hp j i) v
  have hb (k) := Sums.dual (a := crown F Z (socket F k))
    (b := A (socket F k)) (ha k) v
  have h₂ (j) := Sums.weighted hb (F.ends.right j)
  refine h₁.unique ((Sums.vec D (p := fun n => outputRow F
    (fun k => v ⬝ᵥ crown F Z (socket F k) n))
    (P := outputRow F (fun k => v ⬝ᵥ A (socket F k))) h₂ i).congr fun n => ?_)
  rw [mode,one_pow,one_smul,← Matrix.vecMul_vecMul,mode_crown h]

end Annulus

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
end
