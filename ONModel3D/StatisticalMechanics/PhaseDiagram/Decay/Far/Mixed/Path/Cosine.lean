module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Mixed.Path.Packet
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Mixed.Path.Convex

/-! The quadratic and the cosine tested against four positive legs. Both together
give a lower bound for the second coefficient from bounded magnetic tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Mixed.Path

open MeasureTheory
open scoped ENNReal NNReal ComplexConjugate
open QuantumFieldTheory.SpinField.NonGaussian
open QuantumFieldTheory.SpinField.NonGaussian.Bridge
open QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain
open Duration.Cut
open MvPolynomial (X C pderiv)
open Remainder (twins ways total double weigh place integrable_phase continuous_double)

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (g : Bridge.Graph I E)
  {q : I → ℝ}
open scoped Polynomial

/-- The excess of the quadratic over either sign of the trigonometric test. -/
def excess (t c x : ℝ) : ℝ := t ^ 2 / 2 * x ^ 2 + c * (1 - Real.cos (t * x))

theorem continuous_excess (t c : ℝ) : Continuous (excess t c) := by
  unfold excess
  fun_prop

omit [DecidableEq I] in
theorem Valid.cosine {g : Bridge.Graph I E} {a : I → ℝ≥0} {R : Duration.Cut.Poly I}
    (hR : Valid g a 2 R) (hq : 0 ≤ q) (t c : ℝ) (hc : |c| ≤ 1) :
    0 ≤ read g a q R (excess t c) := by
  let G (z : I → Circle) := (planar (place q z) R).re
  have hG : Continuous G := continuous_table _ _
  let M := ∫ z, |G z| * weigh g q z ∂XY.product I
  have hM : 0 ≤ M := integral_nonneg fun z => mul_nonneg (abs_nonneg _) (Remainder.weigh_nonneg _ _ _)
  have hB : 0 ≤ total a q := mul_nonneg zero_le_two
    (Finset.sum_nonneg fun x _ => mul_nonneg (a x).coe_nonneg (hq x))
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set δ := ε / (M + 1) with hδ
  have hd : 0 < δ := by positivity
  obtain ⟨P, hp, hnear⟩ := cosine_approx hB t c hc hd
  have h0 := hR q hq P hp
  have hi (f : ℝ → ℝ) (hf : Continuous f) : Integrable
      (fun z => G z * f (double a q z) * weigh g q z) (XY.product I) :=
    integrable_phase g (F := fun z => G z * f (double a q z))
      (hG.mul (hf.comp (continuous_double a q))) q
  have he : read g a q R (fun x => P.eval x) - read g a q R (excess t c) ≤ δ * M := by
    rw [read, read, ← integral_sub (hi _ P.continuous) (hi _ (continuous_excess t c))]
    unfold M
    rw [← integral_const_mul]
    refine integral_mono ((hi _ P.continuous).sub (hi _ (continuous_excess t c)))
      ((integrable_phase g (F := fun z => |G z|) hG.abs q).const_mul δ) fun z => ?_
    have h1 : |P.eval (double a q z) - excess t c (double a q z)| ≤ δ :=
      hnear _ (abs_le.mp (Remainder.abs_double_le hq z))
    dsimp only
    rw [← sub_mul, ← mul_sub, ← mul_assoc δ]
    refine mul_le_mul_of_nonneg_right ((le_abs_self _).trans ?_) (Remainder.weigh_nonneg _ _ _)
    rw [abs_mul, mul_comm δ]
    exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
  have hs : δ * M ≤ ε := by
    rw [hδ, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  linarith

theorem four_positive (a b w : I → ℝ≥0) (n : ℕ) (hq : 0 ≤ q) (t c : ℝ) (hc : |c| ≤ 1) :
    0 ≤ read g a q (feed w ^ 2 * packet b (n + 2) n) (excess t c) := by
  refine Valid.cosine ?_ hq _ _ hc
  rw [sq, mul_assoc]
  refine Valid.window w fun v => ?_
  rw [mul_left_comm]
  exact Valid.window w (two_pair g a b n · v)

omit [DecidableEq I] in
theorem packet_real (q : I → ℝ) (z : I → Circle) (b w : I → ℝ≥0) (n : ℕ) :
    (planar (place q z) (feed w ^ 2 * packet b (n + 2) n)).re =
      ((planar (place q z) (feed w)) ^ 2 * (planar (place q z) (feed b)) ^ 2).re *
        (‖planar (place q z) (feed b)‖ ^ 2) ^ n := by
  rw [map_mul, map_pow, planar_packet, pow_add, mul_comm ((planar (place q z) (feed b)) ^ n),
    mul_assoc ((planar (place q z) (feed b)) ^ 2), ← mul_pow, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, ← mul_assoc, ← Complex.ofReal_pow, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

open QuantumFieldTheory.SpinField.Critical.Charge (coord continuous_coord joined integral_joined
  coord_joinSpin)

variable {N : ℕ+} {i j : Fin N}

/-- The complex magnetic window on a finite graph. -/
def probe (i j : Fin N) (b : I → ℝ≥0) (σ : I → Spin N) : ℂ :=
  ∑ x, ((b x : ℝ) : ℂ) * coord i j (σ x)

omit [DecidableEq I] in
theorem continuous_probe (i j : Fin N) (b : I → ℝ≥0) : Continuous (probe i j b) :=
  continuous_finsetSum _ fun x _ => continuous_const.mul
    ((continuous_coord i j).comp (continuous_apply x))

/-- The comparison on a finite ferromagnetic graph. -/
theorem graph_cosine (hij : i ≠ j) (a b w : I → ℝ≥0) (n : ℕ) (t c : ℝ) (hc : |c| ≤ 1) :
    0 ≤ ∫ σ : I → Spin N, (probe i j w σ ^ 2 * probe i j b σ ^ 2).re *
      (‖probe i j b σ‖ ^ 2) ^ n * excess t c (2 * ∑ x, (a x : ℝ) * (coord i j (σ x) ^ 2).re) *
      Real.exp (spinEnergy g σ) ∂spinProduct N I := by
  have hD : Continuous fun σ : I → Spin N => 2 * ∑ x, (a x : ℝ) * (coord i j (σ x) ^ 2).re :=
    continuous_const.mul (continuous_finsetSum _ fun x _ => continuous_const.mul
      (Complex.continuous_re.comp (((continuous_coord i j).comp (continuous_apply x)).pow 2)))
  have hF : Continuous fun σ : I → Spin N => (probe i j w σ ^ 2 * probe i j b σ ^ 2).re *
      (‖probe i j b σ‖ ^ 2) ^ n * excess t c (2 * ∑ x, (a x : ℝ) * (coord i j (σ x) ^ 2).re) *
        Real.exp (spinEnergy g σ) :=
    (((Complex.continuous_re.comp (((continuous_probe i j w).pow 2).mul
      ((continuous_probe i j b).pow 2))).mul (((continuous_probe i j b).norm.pow 2).pow n)).mul
        ((continuous_excess t c).comp hD)).mul (Real.continuous_exp.comp (continuous_spinEnergy g))
  rw [integral_joined I hij hF]
  refine integral_nonneg fun u => ?_
  have hz (z : I → Circle) (x : I) :
      coord i j (joined I hij (u, z) x) = place (radius u) z x := coord_joinSpin hij (u x) (z x)
  have hp (z : I → Circle) (f : I → ℝ≥0) :
      probe i j f (joined I hij (u, z)) = planar (place (radius u) z) (feed f) := by
    simp only [probe, hz, planar_feed]
  have hq (z : I → Circle) (x : I) : (place (radius u) z x ^ 2).re =
      radius u x * ((z x : ℂ) ^ 2).re := by
    rw [place, mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt (radius_nonneg u x), Complex.re_ofReal_mul]
  change 0 ≤ ∫ z, _ ∂XY.product I
  refine le_trans (mul_nonneg (Real.exp_pos (drift g fun x => (u x).val)).le
    (four_positive g a b w n (radius_nonneg u) t c hc)) (le_of_eq ?_)
  rw [read, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun z => ?_)
  dsimp only
  simp only [packet_real, hp, hz, hq, energy_joined, weigh, double]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Mixed.Path
end
