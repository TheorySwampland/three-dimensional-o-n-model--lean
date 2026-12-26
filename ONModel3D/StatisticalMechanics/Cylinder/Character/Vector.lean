module

public import ONModel3D.StatisticalMechanics.Cylinder.Character.Gram
import Mathlib.Tactic

/-! Average a rank-one map from the carrier into a Hilbert space.
Only continuity of a single orbit of each vector and preservation
of the norm in the target are needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Character

open MeasureTheory Representation
open scoped InnerProductSpace ComplexConjugate

open Restriction
variable {N d : ℕ+} {R : Action N d}
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
  {U : Representation ℂ (H N) W}

def vector (R : Action N d) (U : Representation ℂ (H N) W)
    (a : Carrier d) (w : W) (x : Carrier d) (g : H N) :=
  ⟪R g.val a,x⟫_ℂ • U g w

variable (hR : IsType R) (hU : ∀ y, Continuous (fun g => U g y))
  (hn : ∀ g y, ‖U g y‖ = ‖y‖)

section

omit [CompleteSpace W]
include hR hU

theorem continuous_vector (a : Carrier d) (w : W) (x : Carrier d) :
    Continuous (vector R U a w x) :=
  (((hR.2.1 a).comp continuous_subtypeVal).inner (𝕜 := ℂ) continuous_const).smul (hU w)

theorem integrable_vector (a : Carrier d) (w : W) (x : Carrier d) :
    Integrable (vector R U a w x) (haar (H N)) :=
  (continuous_vector hR hU a w x).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

end

def vectorMean (a : Carrier d) (w : W) : Carrier d →ₗ[ℂ] W where
  toFun x := ∫ g, vector R U a w x g ∂haar (H N)
  map_add' x y := by
    simpa only [vector,inner_add_right,add_smul] using
      integral_add (integrable_vector hR hU a w x) (integrable_vector hR hU a w y)
  map_smul' c x := by
    simp only [vector,inner_smul_right,mul_smul,integral_smul,RingHom.id_apply]

include hR in
omit [CompleteSpace W] in
theorem vector_move (U : Representation ℂ (H N) W) (a : Carrier d) (w : W)
    (x : Carrier d) (u g : H N) :
    vector R U a w (R u.val x) (u*g) = U u (vector R U a w x g) := by
  simp only [vector,Subgroup.coe_mul,map_mul R,map_mul U,mul_apply_eq_comp,
    Restriction.inner_map hR,map_smul]

include hn in
theorem vector_commute (a : Carrier d) (w : W) (u : H N) (x : Carrier d) :
    vectorMean hR hU a w (R u.val x) = U u (vectorMean hR hU a w x) := by
  let T := (U u).mkContinuous 1 fun y => by rw [hn u,one_mul]
  change (∫ g, vector R U a w (R u.val x) g ∂haar (H N)) =
    T (∫ g, vector R U a w x g ∂haar (H N))
  rw [← integral_mul_left_eq_self _ u]
  simp_rw [vector_move hR]
  exact T.integral_comp_comm (integrable_vector hR hU a w x)

def intertwine (a : Carrier d) (w : W) : IntertwiningMap (restrict R) U :=
  (vectorMean hR hU a w).intertwiningMap_of_isIntertwiningMap _ _
    (vector_commute hR hU hn a w)

theorem intertwine_apply (a : Carrier d) (w : W) (x : Carrier d) :
    intertwine hR hU hn a w x = ∫ g, vector R U a w x g ∂haar (H N) := rfl

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Character
end
