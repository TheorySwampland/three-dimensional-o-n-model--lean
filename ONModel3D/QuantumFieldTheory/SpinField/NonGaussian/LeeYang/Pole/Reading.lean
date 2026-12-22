module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Pole.Beam
public import ONModel3D.StatisticalMechanics.LeeYang.Pressure

/-! Read the constant and the one-leg lines on one sequence of stable approximants, normalized by the same zero-field partition function. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Pole

open Polynomial Filter
open scoped Topology
variable {p q u v : ℝ[X]} {a b : ℝ} {m n : ℕ}

open StatisticalMechanics.LeeYang
open MvPolynomial (affineLineRestriction)
variable {I : Type*} [Fintype I] {N : ℕ+} {i : Fin N} {x e v : Axis I N → ℝ}
    {P : ℕ → MvPolynomial (Axis I N) ℝ} {M : ℝ} {H : (I → Spin N) → ℝ}
    {f g : I → ℝ}
open MeasureTheory


def insertCoeff (y : ℕ → ℝ) (n : ℕ) :=
  ((-Complex.I)^(n+1)).re * momentCoeff y n

theorem tendsto_insert (hr : Reads i x P (fun σ => (Real.exp (H σ) : ℂ)) M)
    (f g : I → ℝ) (n : ℕ) :
    Tendsto (fun j => (MvPolynomial.eval x ((dir (beam f i))^[n] (dir (beam g i) (P j))) : ℂ)) atTop
      (𝓝 ((-Complex.I)^(n+1) *
        ((∫ σ, projection f i σ ^ n * projection g i σ * Real.exp (H σ) ∂prior I N : ℝ) : ℂ))) := by
  obtain ⟨_,h⟩ := reads_power (hr.differentiate (beam_none g i)) (beam_none f i) n
  have ht := h.tendsto
  have he (a b c : ℂ) :
      (-Complex.I*a)^n * (-Complex.I*b*c) = (-Complex.I)^(n+1) * (a^n*b*c) := by ring
  simpa only [signal_projection,phase,ite_true,he,← Complex.ofReal_pow,← Complex.ofReal_mul,
    integral_const_mul,integral_complex_ofReal] using ht

theorem coeff_limit {R : ℕ → MvPolynomial (Axis I N) ℝ} {B : ℕ → ℝ} {r L : ℝ} {z : ℂ}
    (hB : Tendsto (fun j => (B j : ℂ)) atTop (𝓝 (L:ℂ))) (hL : (L:ℂ) ≠ 0)
    (ht : Tendsto (fun j => (MvPolynomial.eval x ((dir e)^[n] (R j)) : ℂ)) atTop (𝓝 (z * (r:ℂ)))) :
    Tendsto (fun j => along x e (B j)⁻¹ (R j) n) atTop
      (𝓝 (z.re * (r/L / n.factorial))) := by
  have hn : (n.factorial:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hs : Tendsto (fun j => ((n.factorial:ℝ) * along x e (B j)⁻¹ (R j) n : ℝ)) atTop
      (𝓝 (z.re * (r/L))) := by
    have he : Tendsto (fun j => (((n.factorial:ℝ) * along x e (B j)⁻¹ (R j) n : ℝ) : ℂ))
        atTop (𝓝 (z * ((r/L:ℝ):ℂ))) := by
      rw [Complex.ofReal_div,← mul_div_assoc]
      refine (ht.div hB hL).congr fun j => ?_
      rw [along,coeff_C_mul,mul_left_comm,coeff_line,Complex.ofReal_mul,Complex.ofReal_inv,
        div_eq_inv_mul]
      rfl
    simpa only [Function.comp_def,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,mul_zero,
      sub_zero] using (Complex.continuous_re.tendsto _).comp he
  simpa only [← mul_div_assoc,mul_div_cancel_left₀ _ hn] using hs.div_const (n.factorial:ℝ)

theorem projected [Nonempty I] (ha : Admits i H) (hf : ∀ j, 0 ≤ f j) (hg : ∀ j, 0 ≤ g j) :
    Bounded (charCoeff (fun n => mean H (fun σ => projection f i σ ^ n)))
      (insertCoeff fun n => mean H (fun σ => projection f i σ ^ n * projection g i σ)) := by
  obtain ⟨hc,x,P,M,r,_,hs,hr⟩ := ha
  let K (σ) := H σ + r
  let B (j : ℕ) := MvPolynomial.eval x (P j)
  have hL : (partition K:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (partition_pos (hc.add_const r)).ne'
  have hB : Tendsto (fun j => (B j:ℂ)) atTop (𝓝 (partition K:ℂ)) := by
    simpa only [integral_complex_ofReal,partition,K,B] using hr.tendsto
  refine pass (l := atTop)
    (f := fun j => along x (beam f i) (B j)⁻¹ (P j))
    (g := fun j => along x (beam f i) (B j)⁻¹ (dir (beam g i) (P j)))
    (tendsto_pi_nhds.mpr fun n => ?_) (tendsto_pi_nhds.mpr fun n => ?_) ?_
  · simp only [charCoeff,momentCoeff,← mean_add_const H _ r]
    exact coeff_limit hB hL (tendsto_line hr f n)
  · simp only [insertCoeff,momentCoeff,← mean_add_const H _ r]
    exact coeff_limit hB hL (tendsto_insert hr f g n)
  filter_upwards [eventually_gt_atTop 0,hB.eventually_ne hL] with j hj hx
  exact beam_bound hs hf hg hj (Complex.ofReal_ne_zero.mp hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Pole
end
