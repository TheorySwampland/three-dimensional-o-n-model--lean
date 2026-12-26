module

public import ONModel3D.StatisticalMechanics.Cylinder.Smoothing.Definition
import Mathlib.Tactic

/-! The trace of an orthogonal matrix is uniquely maximized at the
identity. Adding the dimension makes it nonnegative on the whole group. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Smoothing

open Restriction Character MeasureTheory Finset

variable {N : ℕ+}

theorem raw_one (N : ℕ+) : raw (1 : H N) = (N.val:ℝ) + N.val := by
  change _ + Matrix.trace (1 : Matrix (Fin N) (Fin N) ℝ) = _
  rw [Matrix.trace_one, Fintype.card_fin]

theorem raw_one_pos (N : ℕ+) : 0 < raw (1 : H N) := by
  rw [raw_one]
  exact add_pos (Nat.cast_pos.mpr N.pos) (Nat.cast_pos.mpr N.pos)

theorem raw_nonneg (g : H N) : 0 ≤ raw g := by
  unfold raw
  rw [add_comm, ← neg_le_iff_add_nonneg]
  have h := sum_le_sum (s := univ) fun i _ => (abs_le.mp (Degree.coordinate_abs g.val i i)).1
  simpa [Matrix.trace] using h

theorem one_of_diag {g : H N} (h : ∀ i, g.val.val i i = 1) : g = 1 := by
  refine Subtype.ext (Subtype.ext (Matrix.ext fun i j => ?_))
  change g.val.val i j = (1 : Matrix (Fin N) (Fin N) ℝ) i j
  by_cases hij : i = j
  · subst j
    rw [Matrix.one_apply_eq, h]
  have ho := (Matrix.mem_orthogonalGroup_iff _ _).mp g.val.property
  have he := congrArg (fun A => A i i) ho
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at he
  rw [← sum_erase_add _ _ (mem_univ i), h, one_mul] at he
  have hs := single_le_sum (f := fun k => g.val.val i k * g.val.val i k)
    (fun k _ => mul_self_nonneg _) (mem_erase.mpr ⟨Ne.symm hij, mem_univ j⟩)
  rw [Matrix.one_apply_ne hij]
  nlinarith only [hs, he]

theorem raw_lt {g : H N} (hg : g ≠ 1) : raw g < raw (1 : H N) := by
  have hl (i : Fin N) : g.val.val i i ≤ 1 := (abs_le.mp (Degree.coordinate_abs g.val i i)).2
  have hx : ∃ i, g.val.val i i ≠ 1 := by
    by_contra! h
    exact hg (one_of_diag h)
  obtain ⟨i,hi⟩ := hx
  have he := sum_lt_sum (s := univ) (fun j _ => hl j) ⟨i,mem_univ i, lt_of_le_of_ne (hl i) hi⟩
  rw [raw_one, raw, add_lt_add_iff_left]
  simpa [Matrix.trace] using he

theorem mass_pos (N : ℕ+) (n : ℕ) : 0 < ∫ g : H N, raw g ^ n ∂haar (H N) := by
  have hc := (continuous_raw N).pow n
  exact integral_pos_of_integrable_nonneg_ne_zero hc
    (hc.integrable_of_hasCompactSupport (.of_compactSpace _)) (fun h => pow_nonneg (raw_nonneg h) _)
    (pow_ne_zero n (raw_one_pos N).ne')

theorem kernel_nonneg (n : ℕ) (h : H N) : 0 ≤ kernel N n h :=
  mul_nonneg (inv_nonneg.mpr (mass_pos N n).le) (pow_nonneg (raw_nonneg h) _)

theorem kernel_mass (N : ℕ+) (n : ℕ) : (∫ h, kernel N n h ∂haar (H N)) = 1 := by
  unfold kernel
  rw [integral_const_mul, inv_mul_cancel₀ (mass_pos N n).ne']

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Smoothing
end
