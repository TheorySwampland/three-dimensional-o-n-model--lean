module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Forcing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Shift

/-! Read the contact solution in the chosen gauge and isolate its common scalar correction. -/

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


    [DecidableEq κ] {K : Matrix (κ ⊕ Fin 2) (κ ⊕ Fin 2) J}
    {B : Matrix κ (Fin 2) J} {l : Matrix (Fin 2) κ J} {δ : J}
    (hk : K * Block.bordered P B l = 1)
    (hb : ∀ i, B i c = inputRow F N c U i)
    (hw : W c = inputRow F N c (fun t => e * Z₀ (plain t)))
    (hl : l *ᵥ inputRow F N c R = δ • (l *ᵥ W c))

include g hp h hk hb hw hl

theorem solution :
    Block.solve K (inputRow F N c H) =
      Sum.elim (inputRow F N c R - δ • W c) (Pi.single c m) :=
  Block.local_read hk (eigen g hp h hw) (forced g hp h hb) hl

theorem corrected (s : Sample F N Z₀ Z I q e m D A H U R W t) (hc : t.2.2 = c) :
    H t - U t * m +
      A t ⬝ᵥ (D *ᵥ (Block.solve K (inputRow F N c H) ∘ Sum.inl)) =
    R t - δ * (e * Z₀ (plain t)) := by
  have hs : Block.solve K (inputRow F N c H) ∘ Sum.inl = inputRow F N c R - δ • W c := by
    rw [solution g hp h hk hb hw hl]
    rfl
  rw [hs,Matrix.mulVec_sub,Matrix.mulVec_smul,dotProduct_sub,dotProduct_smul,smul_eq_mul,
    Sample.read g s hc,s.point,hc,add_sub_assoc]

end Annulus

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
end
