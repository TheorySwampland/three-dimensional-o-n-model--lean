module

public import ONModel3D.StatisticalMechanics.Stiffness.Statement
public import ONModel3D.StatisticalMechanics.Stiffness.Ward.Kernel
import Mathlib.MeasureTheory.Integral.Pi

/-! Linear operations on Fourier inversion formulas of lattice kernels.
Translations multiply the symbol by a wave. The point mass has symbol one.
Symbols with the same kernel agree at interior points of continuity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Ward

open Filter MeasureTheory
open scoped Topology

variable {d : ℕ} {K L : (Fin d → ℤ) → ℝ} {F G : (Fin d → ℝ) → ℂ}

/-- The kernel is read from its symbol by Fourier inversion on the cube. -/
structure Reads (K : (Fin d → ℤ) → ℝ) (F : (Fin d → ℝ) → ℂ) : Prop where
  integrable : IntegrableOn F (cube d)
  value : ∀ x : Fin d → ℤ, (∫ k in cube d, wave x k * F k) = (2 * (Real.pi : ℂ)) ^ d * K x

namespace Reads

theorem shift (h : Reads K F) (a : Fin d → ℤ) :
    Reads (fun x => K (x + a)) (fun k => wave a k * F k) where
  integrable := integrable_wave h.integrable a
  value x := by simp only [← h.value (x + a),wave_add,mul_assoc]

theorem add (h : Reads K F) (h' : Reads L G) :
    Reads (fun x => K x + L x) (fun k => F k + G k) where
  integrable := h.integrable.add h'.integrable
  value x := by
    simp only [mul_add]
    rw [integral_add (integrable_wave h.integrable x) (integrable_wave h'.integrable x),
      h.value,h'.value,Complex.ofReal_add,mul_add]

theorem smul (h : Reads K F) (c : ℝ) :
    Reads (fun x => c * K x) (fun k => (c : ℂ) * F k) where
  integrable := Integrable.const_mul h.integrable (c : ℂ)
  value x := by
    simp only [mul_left_comm _ (c : ℂ)]
    rw [integral_const_mul,h.value,Complex.ofReal_mul,mul_left_comm]

theorem sub (h : Reads K F) (h' : Reads L G) :
    Reads (fun x => K x - L x) (fun k => F k - G k) := by
  simpa only [Complex.ofReal_neg,Complex.ofReal_one,neg_one_mul,← sub_eq_add_neg] using
    h.add (h'.smul (-1))

theorem sum {I : Type*} (s : Finset I) {K : I → (Fin d → ℤ) → ℝ} {F : I → (Fin d → ℝ) → ℂ}
    (h : ∀ i, Reads (K i) (F i)) :
    Reads (fun x => ∑ i ∈ s, K i x) (fun k => ∑ i ∈ s, F i k) where
  integrable := integrable_finsetSum _ fun i _ => (h i).integrable
  value x := by
    simp only [Finset.mul_sum,Complex.ofReal_sum]
    rw [integral_finsetSum _ fun i _ => integrable_wave (h i).integrable x]
    exact Finset.sum_congr rfl fun i _ => (h i).value x

theorem congr (h : Reads K F) (hk : ∀ x, L x = K x) : Reads L F := by
  rwa [funext hk]

/-- Two symbols of one kernel agree wherever both are continuous. -/
theorem unique (h : Reads K F) (h' : Reads K G) {p : Fin d → ℝ} (hp : p ∈ interior (cube d))
    (hF : ContinuousAt F p) (hG : ContinuousAt G p) : F p = G p := by
  have hs := h.sub h'
  refine sub_eq_zero.mp (eq_zero_of_integral hs.integrable (fun x => ?_) hp (hF.sub hG))
  rw [hs.value,sub_self,Complex.ofReal_zero,mul_zero]

end Reads

private theorem integral_exp (n : ℤ) :
    (∫ t in Set.Icc (-Real.pi) Real.pi, Complex.exp (Complex.I * (t * (n:ℝ) : ℝ))) =
      if n = 0 then 2 * (Real.pi : ℂ) else 0 := by
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le
    (by linarith [Real.pi_pos])]
  split_ifs with h
  · subst n
    simp
    ring
  · have hc : Complex.I * (n : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr h)
    have he (t : ℝ) : Complex.I * (t * (n:ℝ) : ℝ) = Complex.I * (n : ℂ) * t := by
      push_cast
      ring
    simp only [he]
    rw [integral_exp_mul_complex hc,div_eq_zero_iff,sub_eq_zero]
    left
    rw [Complex.exp_eq_exp_iff_exists_int]
    refine ⟨n,?_⟩
    push_cast
    ring

/-- The unit point mass at the origin has constant symbol one. -/
theorem reads_delta : Reads (d := d) (fun x => if x = 0 then 1 else 0) (fun _ => 1) where
  integrable := (continuous_const : Continuous fun _ : Fin d → ℝ => (1:ℂ)).integrableOn_Icc
  value x := by
    have he (k : Fin d → ℝ) : wave x k * 1 =
        ∏ i, Complex.exp (Complex.I * (k i * (x i : ℝ) : ℝ)) := by
      rw [mul_one,wave,← Complex.exp_sum,Complex.ofReal_sum,Finset.mul_sum]
    simp only [he]
    rw [cube,← Set.pi_univ_Icc,volume_pi,Measure.restrict_pi_pi,
      integral_fintype_prod_eq_prod (fun i t => Complex.exp (Complex.I * (t * (x i : ℝ) : ℝ)))]
    simp only [integral_exp]
    split_ifs with h
    · subst x
      simp
    · obtain ⟨i,hi⟩ := Function.ne_iff.mp h
      rw [Complex.ofReal_zero,mul_zero]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

/-- The midpoint phase of a bond kernel. -/
def phase (a k : Momentum) : ℂ := Complex.exp (Complex.I * (∑ i, k i * a i : ℝ))

theorem norm_phase (a k : Momentum) : ‖phase a k‖ = 1 := by
  rw [phase,mul_comm,Complex.norm_exp_ofReal_mul_I]

theorem continuous_phase (a : Momentum) : Continuous (phase a) := by
  unfold phase
  fun_prop

theorem phase_zero (k : Momentum) : phase 0 k = 1 := by simp [phase]

/-- Absorb the displacement of a lattice symbol into its phase. -/
theorem reads_of_symbol {K : Site → ℝ} {a : Momentum} {F : Momentum → ℂ}
    (h : HasSymbol K a F) : Reads K (fun k => phase a k * F k) where
  integrable := Integrable.bdd_mul h.1 (continuous_phase a).aestronglyMeasurable
    (.of_forall fun k => (norm_phase a k).le)
  value x := by
    have hp : (2 * (Real.pi : ℂ)) ^ 3 ≠ 0 :=
      pow_ne_zero 3 (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    rw [h.2.2 x,mul_div_cancel₀ _ hp]
    refine integral_congr_ae (.of_forall fun k => ?_)
    dsimp only
    rw [← mul_assoc,wave,phase,← Complex.exp_add,← mul_add,← Complex.ofReal_add,
      ← Finset.sum_add_distrib]
    simp only [mul_add]

theorem symbol_continuousAt {K : Site → ℝ} {a : Momentum} {F : Momentum → ℂ}
    (h : HasSymbol K a F) {k : Momentum} (hk : k ∈ interior (cube 3)) (h0 : k ≠ 0) :
    ContinuousAt F k :=
  h.2.1.continuousAt ((isOpen_interior.sdiff isClosed_singleton).mem_nhds ⟨hk,h0⟩)

/-- The symbol of a kernel is unique on the punctured open cube. -/
theorem symbol_unique {K : Site → ℝ} {a : Momentum} {F G : Momentum → ℂ}
    (hF : HasSymbol K a F) (hG : HasSymbol K a G) {k : Momentum}
    (hk : k ∈ interior (cube 3)) (h0 : k ≠ 0) : F k = G k := by
  have hp := (continuous_phase a).continuousAt (x := k)
  refine mul_left_cancel₀ (norm_ne_zero_iff.mp ((norm_phase a k).trans_ne one_ne_zero))
    ((reads_of_symbol hF).unique (reads_of_symbol hG) hk
      (hp.mul (symbol_continuousAt hF hk h0)) (hp.mul (symbol_continuousAt hG hk h0)))

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Ward
end
