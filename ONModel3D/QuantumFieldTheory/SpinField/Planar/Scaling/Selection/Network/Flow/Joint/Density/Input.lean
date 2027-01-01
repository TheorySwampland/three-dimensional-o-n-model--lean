module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Linearity

/-! The homogeneous mode and the integrated insertion use one and the same radial propagator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density

open scoped Matrix Classical

variable {κ J : Type} [CommRing J] [Algebra ℝ J]
    {F : Frame κ} {N : Tuning κ} {Z : Family → J}
    {q : J}

namespace Annulus

variable [Fintype κ] {D P : Matrix κ κ J} (c : Fin 2)
    (h : ∀ k l n, Z (F.stem N l (F.sample N k c,n)) = Z (F.bridge k l (n+1)))

include h in
theorem mode_stem (n : ℕ) (v : κ → J) :
    mode F Z q D n *ᵥ v =
      inputRow F N c (fun t => stem F N Z q t n ⬝ᵥ (D *ᵥ v)) := by
  funext i
  rw [mode,Matrix.smul_mulVec,← Matrix.mulVec_mulVec,Pi.smul_apply,smul_eq_mul]
  change q^(n+1) * (∑ j, bridgeMatrix F Z (n+1) i j * (D *ᵥ v) j) =
    ∑ k, F.ends.left i k • ∑ j, stem F N Z q (F.sample N k c) n j * (D *ᵥ v) j
  simp only [bridgeMatrix,Matrix.of_apply,Fintype.sum_prod_type,Finset.sum_mul,
    Finset.mul_sum,stem,h,Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun l _ => ?_
  rw [mul_smul,smul_mul_assoc,mul_smul_comm,mul_assoc,smul_mul_assoc]

include h in
theorem Kernel.contact (hp : Kernel F Z q D P) {A : Rooted → κ → J}
    (ha : ∀ k i, Sums (fun n => stem F N Z q (F.sample N k c) n i)
      (A (F.sample N k c) i)) (v : κ → J) :
    P *ᵥ v = inputRow F N c (fun t => A t ⬝ᵥ (D *ᵥ v)) := by
  funext i
  refine (hp.apply v i).unique ?_
  have hb (k) := Sums.dot (a := stem F N Z q (F.sample N k c))
    (b := A (F.sample N k c)) (ha k) (D *ᵥ v)
  refine (Sums.weighted hb (F.ends.left i)).congr fun n => ?_
  rw [mode_stem c h]
  rfl

end Annulus

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
end
