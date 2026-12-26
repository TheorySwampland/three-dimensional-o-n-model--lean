module

public import ONModel3D.StatisticalMechanics.Cylinder.Character.Vector
import Mathlib.Tactic

/-! Pair the averaged rank-one operator with a stabilizer
intertwiner. Equivariance removes the group element after a
single orthonormal expansion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Character

open MeasureTheory Representation
open scoped InnerProductSpace ComplexConjugate

open Restriction
variable {N d : ℕ+} {R : Action N d}
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
  {U : Representation ℂ (H N) W}
variable (hR : IsType R) (hU : ∀ y, Continuous (fun g => U g y))
  (hn : ∀ g y, ‖U g y‖ = ‖y‖)

theorem inner_intertwine (a : Carrier d) (w : W) (x : Carrier d) (v : W) :
    ⟪v,intertwine hR hU hn a w x⟫_ℂ =
      ∫ g, ⟪v,vector R U a w x g⟫_ℂ ∂haar (H N) := by
  rw [intertwine_apply]
  exact ((innerSL ℂ v).integral_comp_comm (integrable_vector hR hU a w x)).symm

include hR hU in
omit [CompleteSpace W] in
theorem integrable_inner (a : Carrier d) (w : W) (x : Carrier d) (v : W) :
    Integrable (fun g => ⟪v,vector R U a w x g⟫_ℂ) (haar (H N)) :=
  (continuous_const.inner (𝕜 := ℂ) (continuous_vector hR hU a w x)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

variable {ι : Type} [Fintype ι] (e : OrthonormalBasis ι ℂ (Carrier d))

include hn in
omit [CompleteSpace W] in
theorem pair_sum (F : IntertwiningMap (restrict R) U) (a : Carrier d) (w : W) (g : H N) :
    (∑ j, ⟪F (e j), vector R U a w (e j) g⟫_ℂ) = ⟪F a,w⟫_ℂ := by
  calc
    _ = ⟪F (∑ j, ⟪e j,R g.val a⟫_ℂ • e j),U g w⟫_ℂ := by
      simp only [vector, map_sum, map_smul, sum_inner, inner_smul_right,
        inner_smul_left, inner_conj_symm]
    _ = _ := by rw [e.sum_repr', ← restrict_apply R g, F.isIntertwining, unitary_inner hn]

theorem pairing (F : IntertwiningMap (restrict R) U) (a : Carrier d) (w : W) :
    (∑ j, ⟪F (e j),intertwine hR hU hn a w (e j)⟫_ℂ) = ⟪F a,w⟫_ℂ := by
  simp_rw [inner_intertwine]
  rw [← integral_finsetSum _ (fun j _ => integrable_inner hR hU a w (e j) (F (e j)))]
  simp only [pair_sum hn e F a w, integral_const, probReal_univ, one_smul]

theorem energy (a : Carrier d) (w : W) :
    (∑ j, ‖intertwine hR hU hn a w (e j)‖ ^ 2) = (⟪intertwine hR hU hn a w a,w⟫_ℂ).re := by
  have he := congrArg Complex.re (pairing hR hU hn e (intertwine hR hU hn a w) a w)
  simpa only [← RCLike.re_to_complex, map_sum, inner_self_eq_norm_sq] using he

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Character
end
