module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Channel.Decoder

/-! Reconstruct the density of the actual cell probabilities.
Its error is at most twice that of any choice of cell coefficients,
with no cost for cells of small reference mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Channel.Decoder

open MeasureTheory

variable {W X : Type} [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W]
    [MeasurableSpace X] {ρ : Measure X} (D : Decoder W X ρ) {f : X → ℝ}

def bin (f : X → ℝ) (w : W) := ∫ x in D.word ⁻¹' {w}, f x ∂ρ

def fill (u : W → ℝ) (x : X) := D.weight x * u (D.word x)

theorem sum_bin (hf : Integrable f ρ) : (∑ w, D.bin f w) = ∫ x, f x ∂ρ := by
  simpa only [mul_one,bin] using (decompose D.word D.measurable hf (fun _ => 1)).2.symm

theorem fill_integrable (u : W → ℝ) : Integrable (D.fill u) ρ :=
  (decompose D.word D.measurable D.integrable u).1

theorem integral_fill_abs (u : W → ℝ) :
    (∫ x, |D.fill u x| ∂ρ) = ∑ w, |u w| := by
  refine Eq.trans (integral_congr_ae ?_) (D.balance fun w => |u w|)
  filter_upwards [D.positive] with x hx
  exact Eq.trans (abs_mul _ _) (congrArg (· * |u (D.word x)|) (abs_of_pos hx))

theorem bin_fill (u : W → ℝ) (w : W) : D.bin (D.fill u) w = u w := by
  unfold bin
  refine (integral_congr_ae (g := fun x => D.weight x * u w) ?_).trans ?_
  · filter_upwards [ae_restrict_mem (D.measurable (measurableSet_singleton w))] with x hx
    exact congrArg (D.weight x * ·) (congrArg u (show D.word x = w from hx))
  rw [integral_mul_const,D.unit,one_mul]

theorem approximate (hf : Integrable f ρ) (u : W → ℝ) :
    (∫ x, |D.fill (D.bin f) x - f x| ∂ρ) ≤
      2 * ∫ x, |D.fill u x - f x| ∂ρ := by
  let e (x : X) := D.fill u x - f x
  have he : Integrable e ρ := (D.fill_integrable u).sub hf
  have h : (∫ x, |D.fill (D.bin e) x| ∂ρ) ≤ ∫ x, |e x| ∂ρ := by
    rw [integral_fill_abs,← D.sum_bin he.abs]
    exact Finset.sum_le_sum fun _ _ => abs_integral_le_integral_abs
  have hdiff (w : W) : D.bin e w = u w - D.bin f w := by
    unfold bin e
    rw [integral_sub (D.fill_integrable u).integrableOn hf.integrableOn]
    exact congrArg (· - D.bin f w) (D.bin_fill u w)
  have hi := (D.fill_integrable (D.bin e)).abs
  refine (integral_mono (((D.fill_integrable (D.bin f)).sub hf).abs)
    (he.abs.add hi) ?_).trans ?_
  · intro x
    have hx : D.fill (D.bin f) x - f x = e x - D.fill (D.bin e) x := by
      unfold fill
      rw [hdiff]
      unfold e fill
      ring
    change |D.fill (D.bin f) x - f x| ≤ |e x| + |D.fill (D.bin e) x|
    rw [hx]
    exact abs_sub _ _
  rw [integral_add' he.abs hi,two_mul]
  exact add_le_add le_rfl h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Channel.Decoder
end
