module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Group.Column

/-! A fixed exterior reading belongs to the invariant chart. Test against scalar functionals on the stationary ring to use the real orthonormal basis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Group

open Eliminate (low bandTurn bandTurn_mul)
open Recovery.Letter.Restart.Symmetry (Group3)
open Letter.Packet.Field.Annulus.Symmetry (sector fixed)
open Coordinate (chart component)
open Critical Matrix
open scoped RealInnerProductSpace Classical

variable {κ ι J : Type} [CommRing J] [Algebra ℝ J] [Fintype κ] [Fintype ι]
    {Q : FieldLaw 2} {Δ : ℝ} {s : Spectrum Q Δ}
    {e : OrthonormalBasis κ ℝ (low Q Δ 44)}
    (u : OrthonormalBasis ι ℝ (sector s.system s.orthogonal 44))
    {x : κ → Space J}

theorem fixed_of_components (s : Spectrum Q Δ) (e : OrthonormalBasis κ ℝ (low Q Δ 44))
    (y : low Q Δ 44)
    (hy : ∀ (g : Group3) i, ⟪bandTurn s.system s.orthogonal g (e i),y⟫ = ⟪e i,y⟫) :
    y.val ∈ fixed s.system s.orthogonal := by
  intro g
  let T (k : Group3) := bandTurn s.system s.orthogonal (p := 44) k
  have ht (z : low Q Δ 44) : T g (T g⁻¹ z) = z := by
    unfold T
    rw [← bandTurn_mul,mul_inv_cancel]
    apply Subtype.ext
    rw [Eliminate.bandTurn_apply,map_one]
    rfl
  suffices T g y = y from congrArg Subtype.val this
  apply (chart e).injective
  funext i
  rw [Coordinate.component,Coordinate.component]
  have he : ⟪T g (T g⁻¹ (e i)), T g y⟫ = ⟪T g⁻¹ (e i),y⟫ :=
    (Letter.Packet.Field.Annulus.Symmetry.action s.system s.orthogonal g).inner_map_map
      (T g⁻¹ (e i)).val y.val
  rw [ht] at he
  exact he.trans (hy g⁻¹ i)

theorem Covariant.row (hx : Covariant s e x) (V : Space J →ₗ[J] J)
    (hV : ∀ g y, V (action J g y) = V y) :
    coeff J (Invariant.spread s e u) *ᵥ (coeff J (Invariant.fold s e u) *ᵥ (V ∘ x)) = V ∘ x := by
  apply coeff_fixed
  intro l
  let y := (chart e).symm (l ∘ V ∘ x)
  have hc (i : κ) : ⟪e i,y⟫ = l (V (x i)) := by
    rw [← Coordinate.component]
    exact congrFun ((chart e).apply_symm_apply _) i
  have hy : y.val ∈ fixed s.system s.orthogonal := by
    apply fixed_of_components s e
    intro g i
    rw [← e.sum_inner_mul_inner,hc,← hV g (x i),hx g,map_sum,map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hc j,real_inner_comm,map_smul,smul_eq_mul,← Algebra.smul_def,map_smul,smul_eq_mul]
  have hh := Invariant.expand s e u hy
  rw [show chart e y = l ∘ V ∘ x from (chart e).apply_symm_apply _] at hh
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Group
end
