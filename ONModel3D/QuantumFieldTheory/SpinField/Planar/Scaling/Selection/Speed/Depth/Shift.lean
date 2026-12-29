module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Window

/-! A fixed integer move preserves the visit filter and the speed
scale used for error estimates on either side of a restart. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth

open Asymptotics Filter

/-- Move a fixed number of steps on the mesh, with zero as the lower cutoff. -/
def move (j : ℤ) (n : ℕ) : ℕ := ((n : ℤ) + j).toNat

private theorem move_dist (j : ℤ) (n : ℕ) : Nat.dist n (move j n) ≤ j.natAbs := by
  unfold move Nat.dist
  omega

@[simp] theorem move_one (n : ℕ) : move 1 n = n+1 := by
  unfold move
  omega

variable {l : Filter ℕ} {w : ℕ → ℝ} {K : ℝ}

theorem Reserve.move (hw : Meet.PositiveScale l w) (hr : Reserve l w) (j : ℤ) :
    Tendsto (Depth.move j) l l := by
  apply tendsto_iff_eventually.mpr
  intro P hP
  filter_upwards [hr.all hw hP j.natAbs, hw.large] with n hn hlarge
  exact hn (Depth.move j n) ((Nat.cast_le.mpr (move_dist j n)).trans
    (le_mul_of_one_le_right (Nat.cast_nonneg _) hlarge))

theorem Uniform.move (h : Uniform l w K) (hw : Meet.PositiveScale l w) (hr : Reserve l w)
    (hn : ∀ n, 0 ≤ w n) (j : ℤ) :
    (w ∘ Depth.move j) =O[l] w ∧ w =O[l] (w ∘ Depth.move j) := by
  have hlag := h j.natAbs
  refine ⟨IsBigO.of_bound K ?_, IsBigO.of_bound K ?_⟩
  · filter_upwards [(hr.move hw j).eventually hlag] with n h'
    simp only [Function.comp_apply, Real.norm_of_nonneg (hn _)]
    exact h' n ((Nat.dist_comm _ _).trans_le (move_dist j n))
  · filter_upwards [hlag] with n h'
    simp only [Function.comp_apply, Real.norm_of_nonneg (hn _)]
    exact h' (Depth.move j n) (move_dist j n)

variable {X : Type*} [NormedAddCommGroup X] {f : ℕ → X} {N : ℕ}

theorem Uniform.shift (h : Uniform l w K) (hw : Meet.PositiveScale l w) (hr : Reserve l w)
    (hn : ∀ n, 0 ≤ w n) (j : ℤ) (hf : f =O[l] fun n => w n ^ N) :
    (f ∘ Depth.move j) =O[l] fun n => w n ^ N :=
  (hf.comp_tendsto (hr.move hw j)).trans ((h.move hw hr hn j).1.pow N)

theorem Uniform.next (h : Uniform l w K) (hw : Meet.PositiveScale l w) (hr : Reserve l w)
    (hn : ∀ n, 0 ≤ w n) (hf : f =O[l] fun n => w n ^ N) :
    (fun n => f (n+1)) =O[l] fun n => w n ^ N := by
  exact (h.shift hw hr hn 1 hf).congr_left fun n => by rw [Function.comp_apply, move_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth
end
