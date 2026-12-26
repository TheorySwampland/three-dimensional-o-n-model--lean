module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Geometry

/-! An interior site and a site in the next annulus are separated.
Only legs on the same sheet need this separation. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd

open NonGaussian Replica
open Harmonic.Spatial (point)
open Free (Legs)

variable {n : ℕ} {ε r u : ℝ} {p q v w : Site}

theorem Inside.mono (hp : Inside n r p) (h : r ≤ ε) : Inside n ε p :=
  le_trans hp (div_le_div_of_nonneg_right h (by norm_num))

theorem Near.between (ha : Near n u p q v) : Between n u v := ⟨ha.pos, ha.lower, ha.upper⟩

theorem Between.scale_le (hw : Between n r w) (hr : 16*r ≤ ε) : r ≤ ε := by
  linarith only [hw.pos, hr]

theorem Between.inside (hw : Between n r w) (hr : 16*r ≤ ε) : Inside n ε w := by
  unfold Inside
  linarith only [hw.upper, hr]

theorem Between.dist_inner (hw : Between n r w) (hp : Inside n r p) :
    r/4 ≤ dist (point n p) (point n w) := by
  unfold Inside at hp
  rw [dist_comm, dist_eq_norm]
  exact le_trans (by linarith only [hw.pos, hw.lower, hp])
    (norm_sub_norm_le (point n w) (point n p))

theorem Clear.single (he : 0 < ε) (hp : Inside n ε p) : Clear n ε ε [(true,p)] [] := by
  refine ⟨he, le_rfl, ?_, ?_, ?_⟩ <;> simp [hp]

variable {P N : Legs} {X Y : List Site}

theorem Clear.drop_pack (hf : GateFit n ε u P N X Y) : Clear n ε u P N where
  pos := hf.1.pos
  small := hf.1.small
  left i hi := hf.1.left i (List.mem_append_left _ hi)
  right j hj := hf.1.right j (List.mem_append_left _ hj)
  plain i hi j hj := hf.1.plain i (List.mem_append_left _ hi) j (List.mem_append_left _ hj)

/-- Reversing the packed group preserves separation, since all
remaining positive legs are on the other sheet. -/
theorem GateFit.reverse (hf : GateFit n ε u P [] X Y) : GateFit n ε u P [] Y X := by
  refine ⟨⟨hf.1.pos, hf.1.small, ?_, ?_, ?_⟩, hf.2⟩
  · exact List.forall_mem_append.mpr ⟨(Clear.drop_pack hf).left, hf.1.right⟩
  · exact (List.forall_mem_append.mp hf.1.left).2
  · intro i hi j hj he
    rcases List.mem_append.mp hi with hi | hi
    · obtain ⟨x, _, rfl⟩ := List.mem_map.mp (show j ∈ Gate.pack X from hj)
      exact Bool.false_ne_true ((hf.2 i hi).symm.trans he) |>.elim
    rw [dist_comm]
    exact hf.1.plain j (List.mem_append_right _ hj) i hi he.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd
