module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Symmetry

/-! Average a two-component open state over the signed permutations. This construction works before the exterior functional and the radial power are selected. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Orbit

open Recovery.Letter.Restart.Symmetry (Signed)

variable {J : Type} [CommRing J] [Algebra ℝ J]

theorem sign_mul (g h : Signed (Fin 2)) (i : Fin 2) :
    (g*h).sign i = h.sign i * g.sign (h.perm i) := by
  change (if h.flip i ^^ g.flip (h.perm i) then (-1:ℝ) else 1) = _
  cases hh : h.flip i <;> cases hg : g.flip (h.perm i) <;> simp [Signed.sign,hh,hg]

theorem compose (g h : Signed (Fin 2)) (y : Space J) :
    sign J g (sign J h y) = sign J (g*h) y := by
  refine token_ext (U := (sign J g).comp (sign J h)) (V := sign J (g*h)) ?_ y
  intro x
  rw [AlgHom.comp_apply,sign_token,map_smul,sign_token,sign_token,smul_smul,
    sign_mul,map_mul]
  rfl

theorem identity (y : Space J) : sign J 1 y = y := by
  refine token_ext (U := sign J 1) (V := AlgHom.id J _) ?_ y
  intro x
  rw [sign_token,show (1 : Signed (Fin 2)).sign x.2.2 = 1 from rfl,map_one,one_smul]
  rfl

theorem cancel (g : Signed (Fin 2)) (y : Space J) : sign J g (sign J g⁻¹ y) = y := by
  rw [compose,mul_inv_cancel,identity]

def mean (x : Fin 2 → Space J) (i : Fin 2) :=
  algebraMap ℝ J (Fintype.card (Signed (Fin 2)) : ℝ)⁻¹ • ∑ g : Signed (Fin 2),
    algebraMap ℝ J (g.sign i) • sign J g⁻¹ (x (g.perm i))

theorem carries (x : Fin 2 → Space J) (g : Signed (Fin 2)) : Carries (mean x) g := by
  intro i
  rw [mean,mean,map_smul,map_sum,smul_comm (algebraMap ℝ J (g.sign i))]
  refine congrArg (_ • ·) ?_
  rw [Finset.smul_sum]
  symm
  refine Fintype.sum_equiv (Equiv.mulRight g) _ _ fun h => ?_
  rw [Equiv.coe_mulRight,map_smul,compose,mul_inv_rev,← mul_assoc,mul_inv_cancel,one_mul,
    sign_mul,map_mul,smul_smul]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Orbit
end
