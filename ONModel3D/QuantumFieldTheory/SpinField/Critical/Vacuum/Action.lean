module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum.Gram
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Adjoint maps on the generators descend through all null relations.
This is the polynomial-domain action of UniqueCFT.Field.GNS.Field with
two possibly different maps, allowing complex conjugation of the test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum.Gram

open scoped InnerProductSpace

variable {X : Type*} (K : Gram X) {p q : X → X}

theorem end_ext {A B : Module.End ℂ K.domain} (h : ∀ u, A (K.ket u) = B (K.ket u)) :
    A = B := by
  apply LinearMap.ext
  refine K.domain_induction (P := fun x => A x = B x) ?_ ?_ ?_
  · rw [map_zero,map_zero]
  · intro x y hx hy
    rw [map_add,map_add,hx,hy]
  · intro c u
    rw [map_smul,map_smul,h]

def shift (p : X → X) : (X →₀ ℂ) →ₗ[ℂ] (X →₀ ℂ) := Finsupp.lmapDomain ℂ ℂ p

theorem shift_single (p : X → X) (u : X) (c : ℂ) : shift p (.single u c) = .single (p u) c :=
  Finsupp.mapDomain_single

theorem inner_shift (h : ∀ u v, K.pair (p u) v = K.pair u (q v)) (f g : X →₀ ℂ) :
    ⟪K.lift (shift p f), K.lift g⟫_ℂ = ⟪K.lift f, K.lift (shift q g)⟫_ℂ := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f f' hf hf' => simp only [map_add,inner_add_left,hf,hf']
  | single u c =>
    induction g using Finsupp.induction_linear with
    | zero => simp
    | add g g' hg hg' => simp only [map_add,inner_add_right,hg,hg']
    | single v d =>
      simp only [shift_single,K.lift_single,inner_smul_left,inner_smul_right,K.inner_vector,h]

/-- A linear section of the algebraic quotient. The action below is
independent of which section is used whenever the formal adjoint exists. -/
def representative : K.domain →ₗ[ℂ] (X →₀ ℂ) :=
  (K.lift.rangeRestrict.exists_rightInverse_of_surjective K.lift.range_rangeRestrict).choose

theorem lift_representative (x : K.domain) : K.lift (K.representative x) = x.val := by
  have he := (K.lift.rangeRestrict.exists_rightInverse_of_surjective
    K.lift.range_rangeRestrict).choose_spec
  exact congrArg Subtype.val (DFunLike.congr_fun he x)

def action (p : X → X) : Module.End ℂ K.domain :=
  K.lift.rangeRestrict.comp ((shift p).comp K.representative)

theorem action_lift (h : ∀ u v, K.pair (p u) v = K.pair u (q v))
    (x : K.domain) {f : X →₀ ℂ} (hx : x.val = K.lift f) :
    (K.action p x).val = K.lift (shift p f) := by
  change K.lift (shift p (K.representative x)) = _
  apply K.dense_lift.eq_of_inner_left ℂ
  intro g
  rw [K.inner_shift h,K.inner_shift h,K.lift_representative,hx]

theorem action_ket (h : ∀ u v, K.pair (p u) v = K.pair u (q v)) (u : X) :
    K.action p (K.ket u) = K.ket (p u) := by
  apply Subtype.ext
  rw [K.action_lift h _ (f := .single u 1) rfl,shift_single]
  rfl

theorem action_adjoint (h : ∀ u v, K.pair (p u) v = K.pair u (q v)) (x y : K.domain) :
    ⟪(K.action p x).val, y.val⟫_ℂ = ⟪x.val, (K.action q y).val⟫_ℂ := by
  have he := K.inner_shift h (K.representative x) (K.representative y)
  rw [K.lift_representative,K.lift_representative] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum.Gram
end
