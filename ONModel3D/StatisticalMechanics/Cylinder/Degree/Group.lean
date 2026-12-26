module

public import ONModel3D.StatisticalMechanics.Cylinder.Degree.Coefficient
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.Tactic

/-! The real orthogonal group is a compact second-countable matrix group.
All its coordinates lie in the closed unit interval centered at zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Degree

open Finset

variable {N d : ℕ+} {J : Type} {R : Action N d}

theorem coordinate_abs (g : GroupO N) (i j : Fin N) : |g.val i j| ≤ 1 := by
  have h := (Matrix.mem_orthogonalGroup_iff _ _).mp g.property
  have he := congrArg (fun A => A i i) h
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply_eq] at he
  have hc := single_le_sum (f := fun k => g.val i k * g.val i k)
    (fun k _ => mul_self_nonneg (g.val i k)) (mem_univ j)
  rw [he] at hc
  exact le_of_sq_le_sq (by rw [sq_abs,sq,one_pow]; exact hc) zero_le_one

theorem continuous_coordinate (i j : Fin N) :
    Continuous (fun g : GroupO N => g.val i j) :=
  continuous_subtypeVal.matrix_elem i j

theorem group_closed (N : ℕ+) :
    IsClosed {A | A ∈ Matrix.orthogonalGroup (Fin N) ℝ} := by
  simp only [Matrix.mem_orthogonalGroup_iff]
  exact isClosed_eq (continuous_id.matrix_mul continuous_id.matrix_transpose) continuous_const

theorem group_compact (N : ℕ+) :
    IsCompact {A | A ∈ Matrix.orthogonalGroup (Fin N) ℝ} := by
  let B : Set (Matrix (Fin N) (Fin N) ℝ) := {A | ∀ i j, A i j ∈ Set.Icc (-1) 1}
  have hu : IsCompact B :=
    isCompact_pi_infinite (s := fun _ : Fin N =>
      {x : Fin N → ℝ | ∀ j, x j ∈ Set.Icc (-1) 1}) fun _ =>
        isCompact_pi_infinite (s := fun _ : Fin N => Set.Icc (-1:ℝ) 1) fun _ => isCompact_Icc
  exact hu.of_isClosed_subset (group_closed N) fun A hA i j =>
    abs_le.mp (coordinate_abs (N := N) ⟨A,hA⟩ i j)

instance compact_group (N : ℕ+) : CompactSpace (GroupO N) :=
  isCompact_iff_compactSpace.mp (group_compact N)

instance secondCountable_group (N : ℕ+) : SecondCountableTopology (GroupO N) := by
  let : SecondCountableTopology (Matrix (Fin N) (Fin N) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin N → Fin N → ℝ))
  exact inferInstanceAs (SecondCountableTopology {A | A ∈ Matrix.orthogonalGroup (Fin N) ℝ})

variable [Fintype J]

theorem continuous_entry (i j : J → Fin N) :
    Continuous (fun g : GroupO N => entry g i j) :=
  continuous_finsetProd _ fun a _ => Complex.continuous_ofReal.comp
    (continuous_coordinate (i a) (j a))

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Degree
end
