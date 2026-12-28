module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Seam.Close
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Seam.Patch

/-! # Periodic selection and comparison with arbitrary local models -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Seam

open Harmonic

variable {C N R : ℝ} {ι : Type} [Fintype ι] {X : ℝ → ι → ℝ} {Y : (ι → ℤ) → ℂ}

/-- The selected periodic function agrees to the seam tolerance with
every branch, even one prescribed after the choice was made. -/
theorem Branch.patch (h : Ready C N R) (hd : (Fintype.card ι:ℝ) ≤ 6*N)
    (ha : ∀ x, ∃ F, Branch C N R X Y x F) :
    ∃ F, Charts F (N^16) (width N) (seamCost N) ∧
      ∀ x G, Branch C N R X Y x G → ∀ b : ℝ, |b| ≤ 2*N^16 →
        ‖F (coord x b) - G (coord x b)‖ ≤ seamCost N := by
  choose A hA using ha
  have hp : 0 < N := by linarith only [h.large]
  have hw : 0 < width N := by unfold width; positivity
  have ho (x y t b : ℝ) (k : ℤ) (hx : |x-t| ≤ 2*width N)
      (hy : |y-(t+k*period)| ≤ 2*width N) (hb : |b| ≤ 2*N^16) :
      ‖A x (coord t b) - A y (coord (t+k*period) b)‖ ≤ seamCost N :=
    (hA x).close (hA y) h hd t b k ((abs_sub_comm _ _).trans_le hx)
      ((abs_sub_comm _ _).trans_le hy) hb
  refine ⟨Selection.stitch N A,
    (patch_selection h.large A (fun x => (hA x).holo) ho).1, ?_⟩
  intro x G hG b hb
  have he : x + (↑(-Selection.turns x):ℝ)*period = Selection.phase x := by
    rw [Int.cast_neg, neg_mul, ← sub_eq_add_neg]
    rfl
  have hc := hG.close (hA (Selection.anchor N x)) h hd x b (-Selection.turns x)
    (by rw [sub_self,abs_zero]; positivity)
    (by
      rw [he, abs_sub_comm]
      linarith only [Selection.anchor_close hw x,hw]) hb
  rw [he] at hc
  rw [Selection.stitch_coord, norm_sub_rev]
  exact hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Seam
end
