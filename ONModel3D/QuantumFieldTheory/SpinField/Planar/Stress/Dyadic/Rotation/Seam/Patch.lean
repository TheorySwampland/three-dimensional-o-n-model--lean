module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Seam.Selection

/-! # Patching the selected real-angle charts -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Harmonic

open MeasureTheory

namespace Selection

variable {N : ℝ} {A : ℝ → ℂ → ℂ}

def stitch (N : ℝ) (A : ℝ → ℂ → ℂ) (z : ℂ) :=
  A (anchor N z.re) (coord (phase z.re) z.im)

theorem stitch_coord (N : ℝ) (A : ℝ → ℂ → ℂ) (t b : ℝ) :
    stitch N A (coord t b) = A (anchor N t) (coord (phase t) b) := by
  rw [stitch]
  simp only [coord, Complex.add_re, Complex.add_im, Complex.mul_I_re, Complex.mul_I_im,
    Complex.ofReal_re, Complex.ofReal_im, neg_zero, add_zero, zero_add]

theorem readable (hw : 0 < width N) (hd : ∀ x, Differentiable ℂ (A x)) :
    Readable (stitch N A) where
  across b x y := by
    have he : row (stitch N A) b =
        fun t => A (anchor N t) (coord (phase t) b) := by
      funext t
      exact stitch_coord N A t b
    rw [he]
    let f (i : ℤ × ℤ) (t : ℝ) := A (i.2 * width N) (coord (t - i.1 * period) b)
    exact interval hw x y f (fun i =>
      (hd _).continuous.comp ((horizontal b).comp (continuous_id.sub continuous_const)))
  along x a b := by
    have he : column (stitch N A) x =
        A (anchor N x) ∘ coord (phase x) := by
      funext t
      exact stitch_coord N A x t
    rw [he]
    exact ((hd _).continuous.comp (vertical _)).intervalIntegrable a b

theorem periodic (N : ℝ) (A : ℝ → ℂ → ℂ) (b : ℝ) :
    Function.Periodic (row (stitch N A) b) period := by
  intro x
  rw [row, row, stitch_coord, stitch_coord, phase_periodic x]
  simp only [anchor, slot, phase_periodic x]

end Selection

/-- Angle charts separated by a whole number of periods give a common
periodic selection with the same error on every local rectangle. -/
theorem patch_selection {N : ℝ} (hN : 2000 ≤ N) (A : ℝ → ℂ → ℂ)
    (hd : ∀ x, Differentiable ℂ (A x))
    (hoverlap : ∀ x y t b : ℝ, ∀ k : ℤ, |x-t| ≤ 2*width N →
      |y-(t+k*period)| ≤ 2*width N → |b| ≤ 2*N^16 →
        ‖A x (coord t b) - A y (coord (t+k*period) b)‖ ≤ seamCost N) :
    Charts (Selection.stitch N A) (N^16) (width N) (seamCost N) ∧
      ∀ x b : ℝ, |b| ≤ 2*N^16 → ‖Selection.stitch N A (coord x b)-A x (coord x b)‖ ≤ seamCost N := by
  have hp : 0 < N := by linarith only [hN]
  have hw : 0 < width N := by unfold width; positivity
  have hnear (x t : ℝ) (ht : |t-x| ≤ width N) (b : ℝ) (hb : |b| ≤ 2*N^16) :
      ‖Selection.stitch N A (coord t b)-A x (coord t b)‖ ≤ seamCost N := by
    have he : t + (↑(-Selection.turns t) : ℝ) * period = Selection.phase t := by
      rw [Int.cast_neg, neg_mul, ← sub_eq_add_neg]
      rfl
    have hx : |x-t| ≤ 2*width N := (abs_sub_comm x t).trans_le (by linarith only [ht,hw])
    have hy := Selection.anchor_close hw t
    have h := hoverlap x (Selection.anchor N t) t b (-Selection.turns t) hx
      (by rw [he]; linarith only [hy,hw]) hb
    rw [he] at h
    rw [Selection.stitch_coord, norm_sub_rev]
    exact h
  refine ⟨⟨Selection.readable hw hd, Selection.periodic N A, fun x => ⟨A x, hd x, hnear x⟩⟩, ?_⟩
  exact fun x => hnear x x (by rw [sub_self, abs_zero]; exact hw.le)

theorem patch {N : ℝ} (hN : 2000 ≤ N) (A : ℝ → ℂ → ℂ)
    (hd : ∀ x, Differentiable ℂ (A x))
    (hoverlap : ∀ x y t b : ℝ, ∀ k : ℤ, |x-t| ≤ 2*width N →
      |y-(t+k*period)| ≤ 2*width N → |b| ≤ 2*N^16 →
        ‖A x (coord t b) - A y (coord (t+k*period) b)‖ ≤ seamCost N) :
    ∃ F, Charts F (N^16) (width N) (seamCost N) ∧
      ∀ x b : ℝ, |b| ≤ 2*N^16 → ‖F (coord x b)-A x (coord x b)‖ ≤ seamCost N :=
  ⟨Selection.stitch N A, patch_selection hN A hd hoverlap⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Harmonic
end
