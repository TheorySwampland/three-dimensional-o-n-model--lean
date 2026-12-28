module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Remainder.Lie
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Pair.Map

/-! # The conformal algebra from the paired charge commutator

Pair each vector identity at a separated point. The linear functional
used in the local charge calculation may depend on the two vectors and
the separation. Separation of the first insertion recovers the law on
the entire quotient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier

open MeasureTheory Filter Set
open Grading (Action Form)
open scoped Topology InnerProductSpace

open Critical QFTInfra.Foundation
open Critical.Interaction hiding radius

namespace Ward

open Velocity VectorField

variable {E : Type} [AddCommGroup E] [Module ℝ E]

def Bracket (A : Action E) (G : Space → Form E) : Prop :=
  ∀ z ≠ 0, ∀ x y, ∃ L : (Point 2 → Point 2) →ₗ[ℝ] ℝ,
    (∀ v : Velocity, L v.field = G z (v.act A x) y) ∧
    (∀ v w : Velocity, G z (v.act A (w.act A x) - w.act A (v.act A x)) y =
      -L (lieBracket ℝ v.field w.field))

namespace Bracket

variable {A : Action E} {G : Space → Form E}

private theorem relation (h : Bracket A G)
    (hs : ∀ x, (∀ z ≠ 0, ∀ y, G z x y = 0) → x = 0)
    (v w : Velocity) (x t : E)
    (he : ∀ l : E →ₗ[ℝ] ℝ, ∀ L : (Point 2 → Point 2) →ₗ[ℝ] ℝ,
      (∀ u : Velocity, L u.field = l (u.act A x)) →
        -L (lieBracket ℝ v.field w.field) = l t) :
    v.act A (w.act A x) - w.act A (v.act A x) = t := by
  apply sub_eq_zero.mp
  apply hs
  intro z hz y
  obtain ⟨L,hL,hB⟩ := h z hz x y
  rw [map_sub,LinearMap.sub_apply,hB,he ((G z).flip y) L hL]
  exact sub_self _

theorem of_separated (h : Bracket A G)
    (hs : ∀ x, (∀ z ≠ 0, ∀ y, G z x y = 0) → x = 0) : A.Law where
  dp i x := by
    refine sub_eq_iff_eq_add'.mp (h.relation hs D (P i) x (A.P i x) ?_)
    intro l L hL
    rw [bracket_DP,map_neg,neg_neg,hL]
    rfl
  dk i x := by
    rw [sub_eq_add_neg]
    refine sub_eq_iff_eq_add'.mp (h.relation hs D (K i) x (-A.K i x) ?_)
    intro l L hL
    rw [bracket_DK,hL,map_neg]
    rfl
  dt i x := by
    have he : (M (i+1) (i+2)).act A = A.T i := by fin_cases i <;> rfl
    rw [← he]
    refine sub_eq_zero.mp (h.relation hs D (M (i+1) (i+2)) x 0 ?_)
    intro l L _
    rw [bracket_DM,map_zero,map_zero,neg_zero]
  kp i j x := by
    rw [add_sub_assoc]
    refine sub_eq_iff_eq_add'.mp (h.relation hs (K i) (P j) x
      ((if i = j then (2:ℝ) • A.D x else 0) - (2:ℝ) • A.M i j x) ?_)
    intro l L hL
    rw [bracket_KP]
    split_ifs <;> simp only [map_add,map_smul,map_sub,map_zero,hL,act,smul_eq_mul] <;> ring
  kk i j x := by
    refine sub_eq_zero.mp (h.relation hs (K i) (K j) x 0 ?_)
    intro l L _
    rw [bracket_KK,map_zero,map_zero,neg_zero]
  mp i j k x := by
    rw [add_sub_assoc]
    refine sub_eq_iff_eq_add'.mp (h.relation hs (M i j) (P k) x
      ((if j = k then A.P i x else 0) - (if i = k then A.P j x else 0)) ?_)
    intro l L hL
    rw [bracket_MP]
    split_ifs <;> simp only [map_sub,map_zero,hL,act,neg_sub]
  rotateK i j k x := by
    rw [add_sub_assoc]
    refine sub_eq_iff_eq_add'.mp (h.relation hs (M i j) (K k) x
      ((if j = k then A.K i x else 0) - (if i = k then A.K j x else 0)) ?_)
    intro l L hL
    rw [bracket_MK]
    split_ifs <;> simp only [map_sub,map_zero,hL,act,neg_sub]
  bracket i j x := by
    have he (k : Fin 3) : (M (k+1) (k+2)).act A = A.T k := by fin_cases k <;> rfl
    rw [← he i,← he j]
    refine h.relation hs (M (i+1) (i+2)) (M (j+1) (j+2)) x (-A.M i j x) ?_
    intro l L hL
    rw [bracket_axes,hL,map_neg]
    rfl

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {ω : Spacing → Spacing}
    {n : ℕ → ℕ} {P : Tower.System ν ω n E}
    {R : Tower.Readings P} {B : Action P.carrier}

theorem law (h : Bracket B R.G) (S : Tower.Symmetry P) : B.Law :=
  h.of_separated (R.separated S)

end Bracket
end Ward

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier
end
