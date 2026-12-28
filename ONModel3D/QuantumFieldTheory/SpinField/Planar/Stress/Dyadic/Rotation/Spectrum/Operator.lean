module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum.Action
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # Contractions induced by maps with formal adjoints on a bounded Gram kernel -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Spectrum

open Critical.Vacuum
open scoped Topology InnerProductSpace ComplexConjugate


namespace Descent

variable {X : Type*} {K : Gram X}

/-- A map of the generating set, together with a map representing its adjoint. -/
structure Move (K : Gram X) where
  f : X → X
  g : X → X
  adjoint : ∀ u v, K.pair (f u) v = K.pair u (g v)

namespace Move

def dual (A : Move K) : Move K where
  f := A.g
  g := A.f
  adjoint u v := by rw [← K.hermitian, ← A.adjoint, K.hermitian]

def square (A : Move K) : Move K where
  f u := A.g (A.f u)
  g := fun u => A.g (A.f u)
  adjoint u v := by
    change K.pair (A.dual.f (A.f u)) v = _
    rw [A.dual.adjoint, A.adjoint]
    rfl

def act (A : Move K) := K.action A.f

theorem act_ket (A : Move K) (u : X) : A.act (K.ket u) = K.ket (A.f u) :=
  K.action_ket A.adjoint u

theorem act_dual (A : Move K) (x y : K.domain) :
    ⟪(A.act x).val, y.val⟫_ℂ = ⟪x.val, (A.dual.act y).val⟫_ℂ :=
  K.action_adjoint A.adjoint x y

theorem act_square (A : Move K) :
    A.square.act = A.dual.act * A.act := by
  apply K.end_ext
  intro u
  rw [mul_apply_eq_comp, act_ket, act_ket, act_ket]
  rfl

end Move

abbrev Bounded (K : Gram X) := ∀ u, ‖K.vector u‖ ≤ 1

variable (hK : Bounded K)
include hK

theorem orbit_bound (x : K.domain) : ∃ C : ℝ, ∀ A : Move K, ‖A.act x‖ ≤ C := by
  refine K.domain_induction (P := fun y => ∃ C : ℝ, ∀ A : Move K, ‖A.act y‖ ≤ C)
    ⟨0, by simp⟩ ?_ ?_ x
  · rintro v w ⟨C, hC⟩ ⟨D, hD⟩
    refine ⟨C + D, fun A => ?_⟩
    rw [map_add]
    exact (norm_add_le _ _).trans (add_le_add (hC A) (hD A))
  · intro c u
    refine ⟨‖c‖, fun A => ?_⟩
    rw [map_smul, Move.act_ket, norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hK _)

theorem act_le (A : Move K) (x : K.domain) : ‖A.act x‖ ≤ ‖x‖ := by
  let _ : Nonempty (Move K) := ⟨A⟩
  let g := fun B : Move K => ‖B.act x‖
  obtain ⟨C, hC⟩ := orbit_bound hK x
  have hb : BddAbove (Set.range g) := ⟨C, Set.forall_mem_range.mpr hC⟩
  have hsup : iSup g ≤ (‖x‖ + iSup g) / 2 := by
    apply ciSup_le
    intro B
    have he : g B ^ 2 ≤ ‖x‖ * g B.square := by
      have hi := re_inner_le_norm (𝕜 := ℂ) x.val (B.square.act x).val
      rw [B.act_square, mul_apply_eq_comp, ← B.act_dual, inner_self_eq_norm_sq] at hi
      unfold g
      rw [B.act_square, mul_apply_eq_comp]
      exact hi
    have h := le_ciSup hb B.square
    have hp : 0 ≤ g B.square := norm_nonneg _
    nlinarith [sq_nonneg (‖x‖ - g B.square), norm_nonneg x]
  exact (le_ciSup hb A).trans (by linarith)

def op (h : Bounded K) (A : Move K) : K.Space →L[ℂ] K.Space :=
  let T := (K.domain.subtype.comp A.act).mkContinuous 1
    (fun x => by rw [one_mul]; exact act_le h A x)
  T.extend K.domain.subtypeL

theorem op_domain (A : Move K) (x : K.domain) : op hK A x.val = (A.act x).val := by
  unfold op
  exact ContinuousLinearMap.extend_eq _ (e := K.domain.subtypeL)
    K.dense_domain.denseRange_subtypeVal isometry_subtypeVal.isUniformInducing x

theorem op_vector (A : Move K) (u : X) : op hK A (K.vector u) = K.vector (A.f u) := by
  rw [← K.ket_val u, op_domain, Move.act_ket, K.ket_val]

theorem op_norm (A : Move K) : ‖op hK A‖ ≤ 1 := by
  refine (op hK A).opNorm_le_bound zero_le_one fun x => ?_
  rw [one_mul]
  refine K.dense_domain.denseRange_subtypeVal.induction_on
    (p := fun y => ‖op hK A y‖ ≤ ‖y‖) x
    (isClosed_le (op hK A).continuous.norm continuous_norm) ?_
  intro y
  rw [op_domain]
  exact act_le hK A y

theorem op_adjoint (A : Move K) (x y : K.Space) :
    ⟪op hK A x,y⟫_ℂ = ⟪x, op hK A.dual y⟫_ℂ := by
  have hd := K.dense_domain.denseRange_subtypeVal
  refine (hd.prodMap hd).induction_on (p := fun z =>
    ⟪op hK A z.1,z.2⟫_ℂ = ⟪z.1,op hK A.dual z.2⟫_ℂ)
    (x,y) (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  rintro ⟨u,v⟩
  simp only [Prod.map_apply, op_domain]
  exact A.act_dual u v

omit hK in
theorem ext (A B : K.Space →L[ℂ] K.Space) (h : ∀ u, A (K.vector u) = B (K.vector u)) :
    A = B := by
  apply ContinuousLinearMap.ext
  intro z
  refine K.dense_domain.denseRange_subtypeVal.induction_on
    (p := fun y => A y = B y) z (isClosed_eq A.continuous B.continuous) ?_
  refine K.domain_induction (P := fun x => A x.val = B x.val) ?_ ?_ ?_
  · simp
  · intro x y hx hy
    simp only [Submodule.coe_add, map_add, hx, hy]
  · intro c u
    simp only [Submodule.coe_smul_of_tower, map_smul, K.ket_val, h]

end Descent

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Spectrum
end
