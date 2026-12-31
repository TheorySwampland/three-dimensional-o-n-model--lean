module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Symmetric

/-! Averaging gives exact equivariance on the finite lists, even before the radial state map is applied. This identity can be read over arbitrary stationary coefficient rings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate

open Critical
open Equator.Rigid (normalizedLaw)
open Recovery.Letter.Restart.Symmetry (Group3)
open Letter.Packet.Field.Annulus.Symmetry
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ a b p : ℝ}

theorem turnList_single (g : Group3) (w : Label a b) :
    turnList g (Finsupp.single w 1) = factor g.2 w.val.label • Finsupp.single (turned g w) 1 := by
  rw [turnList,Finsupp.linearCombination_single,one_smul]

theorem turnList_mul (g h : Group3) (c : Label a b →₀ ℝ) :
    turnList g (turnList h c) = turnList (g*h) c := by
  have he : (turnList g).comp (turnList h) = (turnList (g*h) :
      (Label a b →₀ ℝ) →ₗ[ℝ] Label a b →₀ ℝ) := by
    refine Finsupp.lhom_ext' fun w => LinearMap.ext_ring ?_
    change turnList g (turnList h (Finsupp.single w 1)) = turnList (g*h) (Finsupp.single w 1)
    have ht : turned (g*h) w = turned g (turned h w) := Subtype.ext (moved_mul g h _)
    rw [turnList_single,map_smul,turnList_single,turnList_single,Prod.snd_mul,
      factor_mul,smul_smul,ht]
    rfl
  exact DFunLike.congr_fun he c

variable (s : Letter.Packet.Field.Radial.System Q Δ)
    (ho : Interaction.OrthogonalLaw (normalizedLaw Q))
    {κ : Type} [Fintype κ] (e : OrthonormalBasis κ ℝ (low Q Δ p))
    (c : κ → Label a b →₀ ℝ)

def averageList : low Q Δ p →ₗ[ℝ] Label a b →₀ ℝ where
  toFun x := (Fintype.card Group3:ℝ)⁻¹ • ∑ g : Group3, ∑ i,
    ⟪e i,bandTurn s ho g⁻¹ x⟫ • turnList g (c i)
  map_add' x y := by
    simp only [map_add,inner_add_right,add_smul,Finset.sum_add_distrib,smul_add]
  map_smul' a x := by
    simp only [map_smul,RingHom.id_apply,Finset.smul_sum]
    refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun i _ => ?_
    have h := real_inner_smul_right (e i) (bandTurn s ho g⁻¹ x) a
    erw [h,mul_smul]
    exact smul_comm _ _ _

theorem averageList_turn (g : Group3) (x : low Q Δ p) :
    turnList g (averageList s ho e c x) = averageList s ho e c (bandTurn s ho g x) := by
  simp only [averageList,LinearMap.coe_mk,AddHom.coe_mk,map_smul,map_sum,turnList_mul]
  refine congrArg ((Fintype.card Group3:ℝ)⁻¹ • ·) ?_
  refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun h => ?_
  simp only [Equiv.coe_mulLeft,mul_inv_rev,← bandTurn_mul,inv_mul_cancel_right]

theorem turnList_averaged (g : Group3) (j : κ) :
    turnList g (averaged s ho e c j) =
      ∑ i, ⟪e i,bandTurn s ho g (e j)⟫ • averaged s ho e c i := by
  change turnList g (averageList s ho e c (e j)) = _
  rw [averageList_turn]
  conv_lhs => rw [← e.sum_repr (bandTurn s ho g (e j)),map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,e.repr_apply_apply]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate
end
