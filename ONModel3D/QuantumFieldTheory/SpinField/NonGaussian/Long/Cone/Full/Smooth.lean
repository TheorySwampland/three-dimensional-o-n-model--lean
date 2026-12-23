module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full.Window
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Flow.Definition
public import Mathlib.Analysis.Convolution

/-! The potential of a window is continuous and nonnegative, so a mark times such a potential is a window again. The kernel is even, commutes with translations and is symmetric in its two windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full

open MeasureTheory Filter
open State Long.Cone.Flow
open Height.Wave (Space)
open scoped Topology Convolution
variable {U : Space → ℝ} {f g φ a b : Space → ℝ} {r s t : ℝ} {p x y : Space}

/-- An even nonnegative kernel which is continuous off the origin and integrable on balls. -/
structure Kern (U : Space → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ U x
  even : ∀ x, U (-x) = U x
  continuous : ContinuousOn U {x | x ≠ 0}
  integrable : ∀ t, IntegrableOn U (Metric.ball 0 t)

/-- The potential of one window. -/
def pot (U f : Space → ℝ) (x : Space) : ℝ := ∫ y, U (x-y) * f y

theorem tail_nil (U f : Space → ℝ) : tail U [] f = pot U f := rfl
theorem tail_cons (U φ f : Space → ℝ) (l : List (Space → ℝ)) :
    tail U (φ :: l) f = pot U fun y => φ y * tail U l f y := by
  funext x
  simp only [tail,pot,mul_assoc]

theorem Kern.local (h : Kern U) : LocallyIntegrable U := fun x =>
  ⟨Metric.ball 0 (‖x‖+1),Metric.isOpen_ball.mem_nhds (by simp),h.integrable _⟩

theorem pot_convolution (U f : Space → ℝ) :
    pot U f = f ⋆[ContinuousLinearMap.mul ℝ ℝ] U := by
  funext x
  exact integral_congr_ae (.of_forall fun y => mul_comm ..)

theorem Kern.pot_continuous (h : Kern U) (hf : Window f r) : Continuous (pot U f) := by
  rw [pot_convolution]
  exact hf.compact.continuous_convolution_left _ hf.continuous h.local

theorem Kern.pot_nonneg (h : Kern U) (hf : ∀ x, 0 ≤ f x) (x : Space) : 0 ≤ pot U f x :=
  integral_nonneg fun _ => mul_nonneg (h.nonneg _) (hf _)

theorem Kern.integrand (h : Kern U) (hf : Window f r) (x : Space) :
    Integrable fun y => U (x-y) * f y := by
  have := hf.compact.convolutionExists_left (ContinuousLinearMap.mul ℝ ℝ) hf.continuous h.local x
  exact this.congr (.of_forall fun y => mul_comm ..)

theorem Kern.mark (h : Kern U) (hφ : Window φ r) (hf : Window f s) :
    Window (fun y => φ y * pot U f y) r :=
  ⟨hφ.continuous.mul (h.pot_continuous hf),fun x => mul_nonneg (hφ.nonneg x) (h.pot_nonneg hf.nonneg x),
    fun x hx => by rw [hφ.outside x hx,zero_mul]⟩

theorem Kern.pot_mono (h : Kern U) (hf : Window f r) (hg : Window g s) (hh : ∀ x, f x ≤ g x) (x : Space) :
    pot U f x ≤ pot U g x :=
  integral_mono (h.integrand hf x) (h.integrand hg x) fun y => mul_le_mul_of_nonneg_left (hh y) (h.nonneg _)

theorem pot_scale (U f : Space → ℝ) (c : ℝ) (x : Space) : pot U (fun y => c * f y) x = c * pot U f x := by
  rw [pot,pot,← integral_const_mul]
  exact integral_congr_ae (.of_forall fun y => mul_left_comm ..)

/-- A mark whose second factor is bounded on its support. -/
theorem Kern.pot_bound (h : Kern U) (hφ : Window φ r) (hg : Window (fun y => φ y * g y) s) {C : ℝ}
    (hC : ∀ y, φ y ≠ 0 → g y ≤ C) (x : Space) :
    pot U (fun y => φ y * g y) x ≤ C * pot U φ x := by
  rw [← pot_scale]
  refine integral_mono (h.integrand hg x) ((h.integrand hφ x).const_mul C |>.congr
    (.of_forall fun y => mul_left_comm ..)) fun y => mul_le_mul_of_nonneg_left ?_ (h.nonneg _)
  by_cases h0 : φ y = 0
  · simp [h0]
  exact (mul_le_mul_of_nonneg_left (hC y h0) (hφ.nonneg y)).trans_eq (mul_comm ..)

theorem Kern.pot_lower (h : Kern U) (hφ : Window φ r) (hg : Window (fun y => φ y * g y) s) {C : ℝ}
    (hC : ∀ y, φ y ≠ 0 → C ≤ g y) (x : Space) :
    C * pot U φ x ≤ pot U (fun y => φ y * g y) x := by
  rw [← pot_scale]
  refine integral_mono ((h.integrand hφ x).const_mul C |>.congr
    (.of_forall fun y => mul_left_comm ..)) (h.integrand hg x) fun y =>
      mul_le_mul_of_nonneg_left ?_ (h.nonneg _)
  by_cases h0 : φ y = 0
  · simp [h0]
  exact (mul_comm ..).trans_le (mul_le_mul_of_nonneg_left (hC y h0) (hφ.nonneg y))

theorem pot_shift (U f : Space → ℝ) (p x : Space) : pot U (shift p f) x = pot U f (x-p) := by
  refine Eq.trans (integral_congr_ae (.of_forall fun y => ?_))
    (integral_sub_right_eq_self (fun y => U (x-p-y) * f y) p)
  simp only [shift]
  rw [show x-p-(y-p) = x-y by abel]

theorem pot_center (U f : Space → ℝ) (x : Space) : pot U f x = ∫ w, U w * f (x-w) := by
  rw [pot,← integral_sub_left_eq_self _ volume x]
  simp only [sub_sub_cancel]

theorem Kern.symmetric (h : Kern U) (ha : Window a r) (hb : Window b s) :
    ∫ x, a x * pot U b x = ∫ x, b x * pot U a x := by
  let V := (Metric.ball (0:Space) (r+s+1)).indicator U
  have hV : Integrable V := (h.integrable _).integrable_indicator measurableSet_ball
  have he (x y : Space) : a x * (U (x-y) * b y) = a x * (V (x-y) * b y) := by
    by_cases hm : x-y ∈ Metric.ball (0:Space) (r+s+1)
    · simp only [V,Set.indicator_of_mem hm]
    rw [mem_ball_zero_iff,not_lt] at hm
    by_cases hx : r < ‖x‖
    · rw [ha.outside x hx,zero_mul,zero_mul]
    have hy : s < ‖y‖ := by have := norm_sub_le x y; linarith
    simp only [hb.outside y hy,mul_zero]
  have hi : Integrable (fun p : Space × Space => a p.1 * (V (p.1-p.2) * b p.2)) (volume.prod volume) := by
    obtain ⟨C,_,hC⟩ := ha.capped
    have hc := (hb.integrable.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hV)
    refine (hc.bdd_mul (c := C) (f := fun p : Space × Space => a p.1)
      (ha.continuous.comp continuous_fst).aestronglyMeasurable (.of_forall fun p => ?_)).congr
        (.of_forall fun p => ?_)
    · rw [Real.norm_of_nonneg (ha.nonneg _)]
      exact hC _
    · change a p.1 * (b p.2 * V (p.1-p.2)) = _
      rw [mul_comm (b p.2)]
  simp only [pot,← integral_const_mul]
  simp only [he]
  rw [integral_integral_swap hi]
  refine integral_congr_ae (.of_forall fun y => integral_congr_ae (.of_forall fun x => ?_))
  have hx := he x y
  dsimp only at hx ⊢
  rw [← hx,← h.even (y-x),neg_sub]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full
end
