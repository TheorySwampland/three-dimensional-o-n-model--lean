module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.Cross
public import NonzeroQFT.SpectralWedgeShift

/-! Gaussian damping on logarithmic coordinates for (6). Translating
the center will not change the branch bounds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation

open MeasureTheory Filter NonzeroQFT NonzeroQFT.SpectralWedge Set Complex
open scoped Topology

variable {p : ℝ → ℝ → ℂ} {C α s : ℝ}

/-- The damped real trace at the origin of the logarithmic coordinates. -/
def damped (p : ℝ → ℝ → ℂ) (q : ℝ × ℝ) : ℂ :=
  spectralWedgeDamping 0 q.1 q.2 * p (Real.exp q.1) (Real.exp q.2)

namespace Slice

variable (f : Slice rightPlane p)

def gaussian (z : ℂ) (y : ℝ) : ℂ :=
  spectralWedgeDamping 0 z y * f.value (Complex.exp z) (Real.exp y)

def line (s : ℝ) (q : ℝ × ℝ) : ℂ := f.gaussian (q.1 + s * I) q.2

theorem gaussian_trace (x y : ℝ) : f.gaussian x y = damped p (x,y) := by
  simp only [gaussian,damped,← ofReal_exp]
  rw [f.trace (Real.exp x) (Real.exp_pos x)]

theorem line_zero : f.line 0 = damped p := by
  funext q
  simp [line,gaussian_trace]

theorem continuous_line (hs : |s| < Real.pi / 2) : Continuous (f.line s) := by
  let φ (q : ℝ × ℝ) : ℂ × ℝ := (q.1 + s * I,q.2)
  have hφ : Continuous φ := by unfold φ; fun_prop
  have hmap (q) : φ q ∈ band (Real.pi/2) ×ˢ univ := by
    refine ⟨?_,mem_univ _⟩
    simpa [φ,band] using hs
  have hc := f.logarithmic.continuous.comp_continuous hφ hmap
  have hd : Continuous (fun q : ℝ × ℝ => spectralWedgeDamping 0 (q.1 + s * I) q.2) :=
    (differentiable_spectralWedgeDamping 0).continuous.comp
      (show Continuous (fun q : ℝ × ℝ => ((q.1 : ℂ) + s * I,(q.2 : ℂ))) by fun_prop)
  exact hd.mul hc

theorem continuous_damped (f : Slice rightPlane p) : Continuous (damped p) := by
  rw [← f.line_zero]
  exact f.continuous_line (by simp [Real.pi_pos])

theorem gaussian_bound (hC : f.bound ≤ C) (hα : α < Real.pi / 2) (x y : ℝ)
    (hs : |s| ≤ α) :
    ‖f.gaussian (x + s * I) y‖ ≤ spectralWedgeGaussianConstant C α *
      spectralWedgeGaussian (x,y) := by
  have hc := f.nonneg.trans hC
  apply norm_spectralWedgeDamping_mul_le (F := f.value) (A := 0) le_rfl hc
    ((abs_nonneg _).trans hs) hα (by simp) _ x y hs
  intro q y hq
  rw [zero_mul,Real.exp_zero,mul_one]
  exact ((f.size q hq y).trans hC).trans (le_mul_of_one_le_right hc (by simp))

theorem line_bound (hC : f.bound ≤ C) (hα : α < Real.pi / 2) (hs : |s| ≤ α)
    (q : ℝ × ℝ) :
    ‖f.line s q‖ ≤ spectralWedgeGaussianConstant C α * spectralWedgeGaussian q :=
  f.gaussian_bound hC hα _ _ hs

theorem line_integrable (hs : |s| < Real.pi / 2) : Integrable (f.line s) :=
  (integrable_memLp_of_spectralWedgeGaussian_bound (f.continuous_line hs).aestronglyMeasurable
    (f.line_bound le_rfl hs le_rfl)).1

theorem damped_integrable (f : Slice rightPlane p) : Integrable (damped p) := by
  rw [← f.line_zero]
  exact f.line_integrable (by simp [Real.pi_pos])

theorem abs_le_of_between {t : ℝ} (ht : t ∈ uIcc 0 s) : |t| ≤ |s| := by
  rcases mem_uIcc.mp ht with h | h
  · rw [abs_of_nonneg h.1]
    exact h.2.trans (le_abs_self _)
  · rw [abs_of_nonpos h.2]
    exact (neg_le_neg h.1).trans (neg_le_abs _)

theorem gaussian_diff (hs : |s| < Real.pi/2) (y : ℝ) :
    DifferentiableOn ℂ (fun z => f.gaussian z y) {z | z.im ∈ uIcc 0 s} := by
  apply (differentiableOn_spectralWedgeDamping_mul f.diff 0 y).mono
  intro z hz
  change |z.im| < Real.pi/2
  exact (abs_le_of_between hz).trans_lt hs

end Slice

def gaussianBound (C α : ℝ) :=
  spectralWedgeGaussianConstant C α * ∫ p : ℝ × ℝ, spectralWedgeGaussian p

theorem Slice.line_fourier_bound (f : Slice rightPlane p) (hC : f.bound ≤ C)
    (hα : α < Real.pi/2) (hs : |s| ≤ α) (k : ℝ × ℝ) :
    ‖spectralPlaneFourier (f.line s) k‖ ≤ gaussianBound C α := by
  rw [gaussianBound,← integral_const_mul,spectralPlaneFourier]
  apply norm_integral_le_of_norm_le (integrable_spectralWedgeGaussian.const_mul _)
  filter_upwards with x
  rw [norm_mul,Circle.norm_coe,one_mul]
  exact f.line_bound hC hα hs x

theorem Slice.shift_bound (f : Slice rightPlane p) (hC : f.bound ≤ C)
    (hα : α < Real.pi/2) (hs : |s| ≤ α) (k : ℝ × ℝ) :
    ‖spectralPlaneFourier (damped p) k‖ * Real.exp (-(2*Real.pi)*s*k.1) ≤
      gaussianBound C α := by
  have hh : Integrable (fun p : ℝ × ℝ => f.gaussian p.1 p.2) := by
    simp only [Slice.gaussian_trace,Prod.mk.eta]
    exact f.damped_integrable
  have he := spectralPlaneFourier_shift_fst (f.gaussian_diff (hs.trans_lt hα))
    (fun x y _ ht => f.gaussian_bound hC hα x y ((abs_le_of_between ht).trans hs))
    hh (f.line_integrable (hs.trans_lt hα)) k
  change spectralPlaneFourier (f.line s) k = _ at he
  have hb := f.line_fourier_bound hC hα hs k
  rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),mul_comm] at hb
  simpa only [Slice.gaussian_trace,Prod.mk.eta] using hb

theorem Slice.first_decay (f : Slice rightPlane p) (hC : f.bound ≤ C)
    (ha : 0 < α) (hα : α < Real.pi/2) (k : ℝ × ℝ) :
    ‖spectralPlaneFourier (damped p) k‖ * Real.exp (2*Real.pi*α*|k.1|) ≤
      gaussianBound C α := by
  rcases le_total 0 k.1 with h | h
  · simpa only [neg_mul_neg,abs_of_nonneg h] using
      f.shift_bound hC hα ((abs_neg α).trans_le (abs_of_pos ha).le) k
  · simpa only [abs_of_nonpos h,mul_neg,neg_mul] using
      f.shift_bound hC hα (abs_of_pos ha).le k

theorem fourier_swap (p : ℝ → ℝ → ℂ) (k : ℝ × ℝ) :
    spectralPlaneFourier (damped (Function.swap p)) k.swap =
      spectralPlaneFourier (damped p) k := by
  unfold spectralPlaneFourier
  rw [Measure.volume_eq_prod,← integral_prod_swap]
  apply integral_congr_ae
  filter_upwards with x
  simp only [Prod.fst_swap,Prod.snd_swap,damped,Function.swap]
  rw [spectralWedgeDamping_swap,add_comm]

/-- Fourier decay in the maximum norm comes from choosing the coordinate
of largest absolute frequency and the opposite sign of the line shift. -/
theorem fourier_decay (f : Slice rightPlane p) (g : Slice rightPlane (Function.swap p))
    (hf : f.bound ≤ C) (hg : g.bound ≤ C) (ha : 0 < α) (hα : α < Real.pi/2)
    (k : ℝ × ℝ) :
    ‖spectralPlaneFourier (damped p) k‖ * Real.exp (2*Real.pi*α*‖k‖) ≤
      gaussianBound C α := by
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  rcases le_total |k.1| |k.2| with h | h
  · rw [max_eq_right h,← fourier_swap p k]
    exact g.first_decay hg ha hα k.swap
  · rw [max_eq_left h]
    exact f.first_decay hf ha hα k

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation
end
