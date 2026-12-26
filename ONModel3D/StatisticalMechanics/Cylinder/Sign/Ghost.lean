module

public import ONModel3D.StatisticalMechanics.Cylinder.Sign.Definition
import Mathlib.Tactic

/-! Basic properties of the interaction on the enlarged sign graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Sign

open MeasureTheory PhaseDiagram
open FixedCenter.Large
open scoped Topology InnerProductSpace

variable {I T : Type} {N : ℕ+}

variable {A : I → I → ℝ} {c : I → ℝ}

theorem ghost_symm (hs : ∀ i j, A i j = A j i) (c : I → ℝ) :
    ∀ i j, ghost A c i j = ghost A c j i := by
  rintro (_ | i) (_ | j) <;> first | rfl | exact hs i j

theorem ghost_nonneg (hA : ∀ i j, 0 ≤ A i j) (hc : ∀ i, 0 ≤ c i) :
    ∀ i j, 0 ≤ ghost A c i j := by
  rintro (_ | i) (_ | j)
  exacts [le_rfl, hc j, hc i, hA i j]

theorem continuous_extend : Continuous (extend (I := I)) := by
  refine continuous_pi ?_
  rintro (_ | i)
  · exact continuous_const
  exact continuous_apply i

theorem continuous_axis : Continuous (axis (I := I) (N := N)) :=
  continuous_pi fun i => (EuclideanSpace.proj (0:Fin N)).continuous.comp
    (continuous_subtypeVal.comp (continuous_apply i))

variable [Fintype I] [DecidableEq I]

theorem mass_pos (x : I → ℝ) : 0 < mass A c x := Wick.partition_pos _

theorem continuous_mass : Continuous (mass A c) :=
  Wick.continuous_partition.comp continuous_extend

theorem continuous_first (i : I) : Continuous (first A c i) :=
  (Wick.continuous_pair _ _).comp continuous_extend

theorem continuous_entry (i j : I) : Continuous (entry A c i j) :=
  continuous_const.mul ((Wick.continuous_four _ _ _ _).comp continuous_extend)

theorem continuous_m (i : I) : Continuous (fun x => m A c x i) :=
  (continuous_first i).div continuous_mass (fun _ => (mass_pos _).ne')

theorem continuous_M (i j : I) : Continuous (fun x => M A c x i j) :=
  (continuous_entry i j).div continuous_mass (fun _ => (mass_pos _).ne')

theorem entry_comm (hs : ∀ i j, A i j = A j i) (i j : I) (x : I → ℝ) :
    entry A c i j x = entry A c j i x := by
  rw [entry, entry, Wick.four_swap (ghost_symm hs c)]

theorem M_comm (hs : ∀ i j, A i j = A j i) (x : I → ℝ) (i j : I) :
    M A c x i j = M A c x j i := by
  rw [M, entry_comm hs, M]

theorem first_nonneg (hs : ∀ i j, A i j = A j i) (hA : ∀ i j, 0 ≤ A i j)
    (hc : ∀ i, 0 ≤ c i) (i : I) (x : I → ℝ) : 0 ≤ first A c i x :=
  Wick.pair_nonneg (ghost_symm hs c) (ghost_nonneg hA hc) _ _ _

theorem entry_nonneg (hs : ∀ i j, A i j = A j i) (hA : ∀ i j, 0 ≤ A i j)
    (hc : ∀ i, 0 ≤ c i) (i j : I) (x : I → ℝ) : 0 ≤ entry A c i j x :=
  mul_nonneg (by norm_num) (Wick.four_nonneg (ghost_symm hs c) (ghost_nonneg hA hc) _ _ _ _ _)

theorem m_nonneg (hs : ∀ i j, A i j = A j i) (hA : ∀ i j, 0 ≤ A i j)
    (hc : ∀ i, 0 ≤ c i) (x : I → ℝ) (i : I) : 0 ≤ m A c x i :=
  div_nonneg (first_nonneg hs hA hc i x) (mass_pos x).le

theorem M_nonneg (hs : ∀ i j, A i j = A j i) (hA : ∀ i j, 0 ≤ A i j)
    (hc : ∀ i, 0 ≤ c i) (x : I → ℝ) (i j : I) : 0 ≤ M A c x i j :=
  div_nonneg (entry_nonneg hs hA hc i j x) (mass_pos x).le

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Sign
end
