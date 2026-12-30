module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Sign

/-! The signed action commutes with radial propagation. The simultaneous sign reversal multiplies an ordinary word by the parity of its length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark

open Critical (Spacing)
open Recovery.Letter.Restart.Symmetry (Signed)

variable {J : Type} [CommRing J] [Algebra ℝ J] {B : Spacing}
    {L : Space J →ₗ[J] J} {g : Signed (Fin 2)} {x : Fin 2 → Space J}

omit [Algebra ℝ J] in
theorem token_ext {U V : Space J →ₐ[J] Space J} (h : ∀ z, U (token J z) = V (token J z))
    (y : Space J) : U y = V y := by
  induction y using AddMonoidAlgebra.induction_on with
  | of w =>
    change U (AddMonoidAlgebra.single w 1) = V (AddMonoidAlgebra.single w 1)
    induction w using Multiset.induction_on with
    | empty => exact (map_one U).trans (map_one V).symm
    | cons i w ih =>
      have he : (AddMonoidAlgebra.single (i ::ₘ w) (1 : J) : Space J) =
          token J i * AddMonoidAlgebra.single w 1 := by
        rw [token,Speed.Depth.Radial.Magnetic.Word.Cut.Free.token,
          AddMonoidAlgebra.single_mul_single,one_mul,Multiset.singleton_add]
      rw [he,map_mul,map_mul,h,ih]
  | add _ _ hx hy => rw [map_add,map_add,hx,hy]
  | smul _ _ hy => rw [map_smul,map_smul,hy]

theorem sign_move (g : Signed (Fin 2)) (a : Spacing) (y : Space J) :
    sign J g (move J a y) = move J a (sign J g y) := by
  refine token_ext (U := (sign J g).comp (move J a)) (V := (move J a).comp (sign J g)) ?_ y
  intro z
  rw [AlgHom.comp_apply,AlgHom.comp_apply,move_token,sign_token,sign_token,map_smul,move_token]
  rfl

theorem sign_radial (g : Signed (Fin 2)) (B : Spacing) (y : Space J) (n : ℕ) :
    sign J g ((radial J B^n) y) = (radial J B^n) (sign J g y) := by
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ n ih =>
    rw [pow_succ']
    change sign J g (move J _ ((radial J B^n) y)) = move J _ ((radial J B^n) (sign J g y))
    rw [sign_move,ih]

def negative : Signed (Fin 2) := ⟨1,fun _ => true⟩

theorem sign_negative (J : Type) [CommRing J] [Algebra ℝ J] (w : Family) :
    sign J negative (word J w) = ((-1 : J)^w.1) • word J w := by
  have he (z : Leg) : sign J negative (token J z) = (-1 : J) • token J z := by
    rw [sign_token]
    simp [negative,Signed.sign]
  rw [word,map_prod]
  simp only [he,Finset.prod_smul,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark
end
