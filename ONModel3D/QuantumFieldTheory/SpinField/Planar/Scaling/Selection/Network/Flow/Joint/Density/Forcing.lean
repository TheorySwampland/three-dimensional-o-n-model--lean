module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Sample

/-! Derive the homogeneous point mode and the inhomogeneous row equation before bordering. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density

open QFTInfra.Foundation (Point)
open scoped Matrix Classical

namespace Annulus

variable {κ J : Type} [Fintype κ] [CommRing J] [Algebra ℝ J]
    {F : Frame κ} {N : Tuning κ} {Z₀ Z : Family → J} {I : Family → Point 2 → J}
    {q e m : J} {D P : Matrix κ κ J}

variable [FiniteDimensional ℝ J] {A : Rooted → κ → J} {H U R : Rooted → J}
    {W : Fin 2 → κ → J} {t : Rooted} {c : Fin 2}
    (g : ∀ k, Sample F N Z₀ Z I q e m D A H U R W (F.sample N k c))
    (hp : Kernel F Z q D P)
    (h : ∀ k l n, Z (F.stem N l (F.sample N k c,n)) = Z (F.bridge k l (n+1)))

include g hp h

theorem eigen (hw : W c = inputRow F N c (fun t => e * Z₀ (plain t))) :
    P *ᵥ W c = W c := by
  rw [Kernel.contact c h hp (A := A) (fun k => (g k).edge)]
  refine Eq.trans ?_ hw.symm
  funext i
  exact Finset.sum_congr rfl fun k _ => congrArg (F.ends.left i k • ·) (g k).point.symm

theorem forced {B : Matrix κ (Fin 2) J}
    (hb : ∀ i, B i c = inputRow F N c U i) :
    inputRow F N c R = inputRow F N c H - B *ᵥ Pi.single c m +
      P *ᵥ inputRow F N c R := by
  rw [Kernel.contact c h hp (A := A) (fun k => (g k).edge),Matrix.mulVec_single]
  funext i
  have hs (k) : R (F.sample N k c) = H (F.sample N k c) - U (F.sample N k c) * m +
      A (F.sample N k c) ⬝ᵥ (D *ᵥ inputRow F N c R) :=
    Sample.read g (g k) rfl
  change _ = inputRow F N c H i - B i c * m +
    inputRow F N c (fun t => A t ⬝ᵥ (D *ᵥ inputRow F N c R)) i
  rw [hb]
  simp only [inputRow,hs,smul_add,smul_sub,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,Finset.sum_mul,smul_mul_assoc]

end Annulus

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
end
