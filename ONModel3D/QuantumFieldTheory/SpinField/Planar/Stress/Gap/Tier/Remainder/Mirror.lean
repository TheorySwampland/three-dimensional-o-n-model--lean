module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Remainder.Covariant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Remainder.Heat

/-! # From signed permutations to the actual lattice mirrors

Translations and special conformal parameters are polar vectors.
The three rotation generators are axial, so a physical reflection
acts on them by a half turn. The finite invariant levels come from
the prediction filtration of the separated quotient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier

open MeasureTheory Filter Set
open Grading (Action Form)
open scoped Topology InnerProductSpace

open Critical QFTInfra.Foundation
open Critical.Interaction hiding radius

namespace Ward.Covariant

open Tower (Motion point planeMotion planeMotion_basis planeMotion_face planeMotion_loc)
open Coordinate

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {ω : Spacing → Spacing}
    {n : ℕ → ℕ} {E : Type} [AddCommGroup E] [Module ℝ E] {P : Tower.System ν ω n E}
    {A : Action P.carrier} {S : Tower.Symmetry P}
    {B : Form P.carrier} {m : ℕ} {d : ℝ}

private theorem components (T : Fin 3 → Module.End ℝ P.carrier) (u : Space) (x : P.carrier) :
    physical T u x = ∑ i, u i • T i x := by
  rw [Fin.sum_univ_three]
  rfl

private theorem carry (g : Motion) (ε : ℝ) (T : Fin 3 → Module.End ℝ P.carrier)
    (ht : ∀ i x, S.rotate g (T (g.1 i) x) = (ε*sign g i) • T i (S.rotate g x))
    (u : Space) (x : P.carrier) :
    S.rotate g (physical T u x) =
      ε • physical T (point.symm (g.loc (point u))) (S.rotate g x) := by
  rw [components,components,map_sum,Finset.smul_sum]
  rw [← Equiv.sum_comp g.1 (fun i => S.rotate g (u i • T i x))]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hu : point.symm (g.loc (point u)) i = sign g i * u (g.1 i) := rfl
  rw [map_smul,ht,hu,smul_smul,smul_smul]
  congr 1
  ring

theorem shift_mirror (h : Covariant A S) (a : Space) (ha : Normal a)
    (u : Space) (x : P.carrier) :
    S.J a (shift A u x) = -shift A (turn a u) (S.J a x) := by
  have he := carry (S := S) (planeMotion a) 1 A.P
    (fun i x => by rw [one_mul]; exact h.polar _ i x) u x
  rw [planeMotion_loc ha,ContinuousLinearEquiv.symm_apply_apply,one_smul,
    physical_neg,LinearMap.neg_apply] at he
  exact he

theorem lower_mirror (h : Covariant A S) (a : Space) (ha : Normal a)
    (u : Space) (x : P.carrier) :
    S.J a (lower A u x) = -lower A (turn a u) (S.J a x) := by
  have he := carry (S := S) (planeMotion a) 1 A.K
    (fun i x => by rw [one_mul]; exact h.special _ i x) u x
  rw [planeMotion_loc ha,ContinuousLinearEquiv.symm_apply_apply,one_smul,
    physical_neg,LinearMap.neg_apply] at he
  exact he

theorem vertical (h : Covariant A S) : Vertical A (S.J (basis 2)) :=
  Vertical.of_motion (h.shift_mirror _ (.coord 2)) (h.lower_mirror _ (.coord 2))

private theorem axial (h : Covariant A S) (a : Space) (ha : Normal a) (i : Fin 3)
    (x : P.carrier) : S.rotate (planeMotion a) (A.T ((planeMotion a).1 i) x) =
      ((-1:ℝ)*sign (planeMotion a) i) • A.T i (S.rotate (planeMotion a) x) := by
  have hm := h.rotate (planeMotion a) (i+1) (i+2) x
  cases ha with
  | coord j =>
    rw [planeMotion_basis] at hm ⊢
    fin_cases i <;> fin_cases j <;>
      norm_num [sign,Motion.coord,direction,Grading.Action.M,Fin.reduceAdd] at hm ⊢ <;>
      exact hm
  | diagonal =>
    rw [planeMotion_face] at hm ⊢
    fin_cases i <;>
      norm_num [sign,Motion.face,direction,Grading.Action.M,Fin.reduceAdd,
        Equiv.swap_apply_def] at hm ⊢ <;>
      first | exact hm | linear_combination (norm := module) -hm

theorem along_mirror (h : Covariant A S) (a : Space) (ha : Normal a)
    (u : Space) (x : P.carrier) :
    S.J a (along A u x) = along A (turn a u) (S.J a x) := by
  have he := carry (S := S) (planeMotion a) (-1) A.T (h.axial a ha) u x
  rw [planeMotion_loc ha,ContinuousLinearEquiv.symm_apply_apply,neg_one_smul,
    physical_neg,LinearMap.neg_apply,neg_neg] at he
  exact he

theorem orbit (h : Covariant A S) (R : Tower.Readings P) (ha : A.Law)
    (hb : A.Radial B) (hm : m ≤ 4)
    (hr : ∀ i p x, x ∈ P.quotient.space p → A.T i x ∈ P.quotient.space p) :
    OrbitData A (P.quotient.space 3) S.J m d where
  law := ha
  radial := ⟨B,hb⟩
  spin := hm
  finite := P.quotient_finite R.twist R.growing 3
  rotate i := hr i 3
  cover x hx := by
    obtain ⟨p,hp⟩ := P.quotient.covers x
    have : FiniteDimensional ℝ (P.quotient.space p) := P.quotient_finite R.twist R.growing p
    exact ⟨sector A (P.quotient.space p) m d,⟨hp,hx⟩,inf_le_right,sector_finite,
      fun i _ hy => sector_axis ha (fun j => hr j p) i hy⟩
  actual a _ hx := h.moved (planeMotion a) hx
  actualType a _ _ hx := h.stable (planeMotion a) hx
  involution := S.involution
  conjugate := h.along_mirror
  perpendicular := S.perpendicular

end Ward.Covariant

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier
end
