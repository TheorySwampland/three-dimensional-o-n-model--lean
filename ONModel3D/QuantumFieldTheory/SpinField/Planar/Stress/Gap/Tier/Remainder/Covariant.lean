module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Remainder.Velocity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Remainder.Sector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Pair.Geometry

/-! # Signed permutation covariance of the physical flux velocities

The two polar-vector families transform with one coordinate sign.
Rotations carry two signs. Taking the sum of the squares over all
ordered pairs removes the signs and the permutation simultaneously. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier

open MeasureTheory Filter Set
open Grading (Action Form)
open scoped Topology InnerProductSpace

open Critical QFTInfra.Foundation
open Critical.Interaction hiding radius

namespace Ward

open Tower (Motion)
open Velocity

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {ω : Spacing → Spacing}
    {n : ℕ → ℕ} {E : Type} [AddCommGroup E] [Module ℝ E] {P : Tower.System ν ω n E}

/-- The flux of a pushed velocity is the push of the original flux. -/
def Covariant (A : Action P.carrier) (S : Tower.Symmetry P) : Prop :=
  ∀ (g : Motion) (v w : Velocity) (s : ℝ),
    (∀ x, g.loc (v.field x) = s • w.field (g.loc x)) →
    ∀ x, S.rotate g (v.act A x) = s • w.act A (S.rotate g x)

namespace Covariant

variable {A : Action P.carrier} {S : Tower.Symmetry P}
    {x : P.carrier} {m : ℕ} {d p : ℝ}

def sign (g : Motion) (i : Fin 3) : ℝ := direction (g.2 i)

theorem sign_square (g : Motion) (i : Fin 3) : sign g i ^ 2 = 1 := by
  cases hi : g.2 i <;> norm_num [sign,direction,hi]

theorem coordinate (g : Motion) (v : Point 2) (i : Fin 3) :
    g.loc v i = sign g i * v (g.1 i) := rfl

theorem squared_radius (g : Motion) (v : Point 2) : radius (g.loc v)^2 = radius v^2 := by
  rw [Geometry.radius_sq,Geometry.radius_sq,dotProduct,dotProduct]
  refine Eq.trans ?_ (Equiv.sum_comp g.1 (fun i => v i * v i))
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coordinate,← sq,mul_pow,sign_square,one_mul,sq]

theorem moved_axis (g : Motion) (i : Fin 3) :
    g.loc (QFTInfra.CFT.axis (g.1 i)) = sign g i • QFTInfra.CFT.axis i := by
  funext j
  by_cases h : j = i
  · subst j
    simp [coordinate,QFTInfra.CFT.axis]
  simp [coordinate,QFTInfra.CFT.axis,h]

theorem polar (h : Covariant A S) (g : Motion) (i : Fin 3) (x : P.carrier) :
    S.rotate g (A.P (g.1 i) x) = sign g i • A.P i (S.rotate g x) := by
  refine h g (.P (g.1 i)) (.P i) (sign g i) (fun v => ?_) x
  change g.loc (-QFTInfra.CFT.axis (g.1 i)) = sign g i • (-QFTInfra.CFT.axis i)
  rw [map_neg,moved_axis,smul_neg]

theorem special (h : Covariant A S) (g : Motion) (i : Fin 3) (x : P.carrier) :
    S.rotate g (A.K (g.1 i) x) = sign g i • A.K i (S.rotate g x) := by
  refine h g (.K (g.1 i)) (.K i) (sign g i) (fun v => ?_) x
  change g.loc (-WardFlux.specialField v (g.1 i)) = sign g i • (-WardFlux.specialField (g.loc v) i)
  rw [WardFlux.specialField,WardFlux.specialField,map_neg,map_sub,
    map_smul,map_smul,moved_axis,squared_radius,coordinate]
  cases hi : g.2 i <;> norm_num [sign,direction,hi]

theorem rotate (h : Covariant A S) (g : Motion) (i j : Fin 3) (x : P.carrier) :
    S.rotate g (A.M (g.1 i) (g.1 j) x) =
      (sign g i * sign g j) • A.M i j (S.rotate g x) := by
  refine h g (.M (g.1 i) (g.1 j)) (.M i j) (sign g i * sign g j) (fun v => ?_) x
  rw [Velocity.rotation,Velocity.rotation,map_sub,map_smul,map_smul,moved_axis,
    moved_axis,coordinate,coordinate]
  cases hi : g.2 i <;> cases hj : g.2 j <;>
    norm_num [sign,direction,hi,hj] <;> module

theorem scale (h : Covariant A S) (g : Motion) (x : P.carrier) :
    S.rotate g (A.D x) = A.D (S.rotate g x) := by
  simpa only [act,one_smul] using h g .D .D 1 (fun v => (one_smul ℝ (g.loc v)).symm) x

private theorem doubled (A : Action P.carrier) (x : P.carrier) :
    (2:ℝ) • A.casimir x = -(∑ i, ∑ j, A.M i j (A.M i j x)) := by
  simp only [Grading.Action.casimir,Fin.sum_univ_three,Grading.Action.M,
    LinearMap.zero_apply,LinearMap.neg_apply,map_neg]
  module

theorem casimir (h : Covariant A S) (g : Motion) (x : P.carrier) :
    S.rotate g (A.casimir x) = A.casimir (S.rotate g x) := by
  have he (i j : Fin 3) :
      S.rotate g (A.M (g.1 i) (g.1 j) (A.M (g.1 i) (g.1 j) x)) =
        A.M i j (A.M i j (S.rotate g x)) := by
    rw [h.rotate,h.rotate,map_smul,smul_smul,← sq,mul_pow,sign_square,sign_square,
      one_mul,one_smul]
  have hh : (∑ i, ∑ j, S.rotate g (A.M i j (A.M i j x))) =
      ∑ i, ∑ j, A.M i j (A.M i j (S.rotate g x)) := by
    rw [← Equiv.sum_comp g.1 (fun i => ∑ j, S.rotate g (A.M i j (A.M i j x)))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Equiv.sum_comp g.1 (fun j => S.rotate g (A.M (g.1 i) j (A.M (g.1 i) j x)))]
    exact Finset.sum_congr rfl fun j _ => he i j
  apply smul_right_injective (P.carrier) (by norm_num : (2:ℝ) ≠ 0)
  change (2:ℝ) • S.rotate g (A.casimir x) = (2:ℝ) • A.casimir (S.rotate g x)
  rw [← map_smul,doubled,doubled,map_neg,map_sum]
  simp only [map_sum,hh]

theorem stable (h : Covariant A S) (g : Motion) (hx : x ∈ isotype A m d) :
    S.rotate g x ∈ isotype A m d := by
  obtain ⟨hp,hs⟩ := mem_isotype.mp hx
  refine ⟨⟨?_,fun i => ?_⟩,?_⟩
  · rw [← h.scale,hp.eigen,map_smul]
  · have he := h.special g i x
    rw [hp.kill,map_zero] at he
    have hi : sign g i ≠ 0 := by
      intro hz
      have hh := sign_square g i
      rw [hz] at hh
      norm_num at hh
    exact (smul_eq_zero.mp he.symm).resolve_left hi
  unfold Grading.Action.Spin at *
  rw [← h.casimir,hs,map_smul]

theorem moved (h : Covariant A S) (g : Motion)
    (hx : x ∈ sector A (P.quotient.space p) m d) :
    S.rotate g x ∈ sector A (P.quotient.space p) m d :=
  ⟨S.rotate_stable g x hx.1,h.stable g hx.2⟩

theorem orient (h : Covariant A S) (i : Fin 3) (x : P.carrier)
    (hx : x ∈ sector A (P.quotient.space p) m d) :
    S.orient i x ∈ sector A (P.quotient.space p) m d :=
  h.moved _ hx

end Covariant
end Ward

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier
end
