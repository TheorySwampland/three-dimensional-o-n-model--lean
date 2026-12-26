module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Harmonic.Quadratic
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Band.Result
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Harmonic.Mixed

/-! The replica bound at the four-plane exponent controls signed
fourth harmonics. Polarizing across the two coordinate planes and rotating
by eighth turns produce the real and imaginary quadratic products. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Harmonic

open Filter PhaseDiagram
open Five.Harmonic (Upper second imaginary fourth easy outside eighth)
open Moderate.Coupling (Distinct)
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open scoped ComplexConjugate

variable {N : ℕ+} {β q : ℝ} {u v a b c d : Fin N}

open Five.Harmonic (continuous_second dominated_second continuous_fourth exp_fourth_torus
  moment pair_pos fourth_eq eighth_other second_eighth mixed_eq)

theorem fourth_unit (hN : 4 ≤ N.val) (hβ : 0 < β) (hp : Four.PressureBound β u v)
    (huv : u ≠ v) (hab : a ≠ b) {ε : ℝ} (hε : |ε| = 1) :
    Upper β Four.harmonic (fun s => ε * fourth a b s) := by
  have h := easy_upper hp
  have hs := (second_upper hN h huv hab).signed
    ((second_upper hN h huv hab.symm).congr fun _ => by simp [second])
  obtain ⟨C, hC, hc⟩ := Band.replica hβ (continuous_second a b) (dominated_second hβ a b) hs
  have hh : 1 ≤ Four.harmonic := by norm_num [harmonic, eta, alpha, Q]
  have hu : Upper β Four.harmonic (fun s => ε / 512 * fourth a b s) := by
    refine Upper.of_small hh ((continuous_fourth a b).const_mul _) ⟨C, hC, fun t ht ht' => ?_⟩
    filter_upwards [hc t ht ht'] with k hk
    have he : 512 * |t * (ε / 512)| = t := by
      rw [abs_mul, abs_of_pos ht, abs_div, hε, abs_of_pos (by norm_num : (0 : ℝ) < 512)]
      ring
    have hm := exp_fourth_torus hβ.le (dyadicProjection k) hab (t * (ε / 512))
    rw [he] at hm
    have hl := (Real.log_le_iff_le_exp
      (pair_pos β (dyadicProjection k) (continuous_second a b) t)).mp hk
    simpa only [moment, ← Finset.mul_sum, mul_assoc] using hm.trans hl
  exact (hu.scale (by norm_num : (0 : ℝ) < 512)).congr fun _ => by ring

theorem product_upper (h : ∀ {i j : Fin N}, i ≠ j → ∀ {ε : ℝ}, |ε| = 1 →
    Upper β q (fun s => ε * fourth i j s)) (hd : Distinct a b c d) :
    Upper β q (fun s => second a b s * second c d s) := by
  have hn : |(-1 : ℝ)| = 1 := by simp
  have h₁ := (h hd.ad abs_one).add (h hd.bc abs_one)
  have h₂ := (h hd.ac hn).add (h hd.bd hn)
  refine ((h₁.add h₂).scale (by norm_num : (0 : ℝ) < 1/6)).congr fun s => ?_
  simp only [fourth_eq, second]
  ring

theorem second_endpoint (hN : 4 ≤ N.val) (hβ : 0 < β) (hp : Four.PressureBound β u v)
    (huv : u ≠ v) (hd : Distinct a b c d) :
    Upper β Four.harmonic (endpoint a b c d 2) := by
  have hr := product_upper (β := β) (q := Four.harmonic)
    (fun hij _ hε => fourth_unit hN hβ hp huv hij hε) hd
  have hi : Upper β Four.harmonic (fun s => imaginary a b s * imaginary c d s) := by
    refine ((hr.rotate (eighth hd.cd)).rotate (eighth hd.ab)).congr fun s => ?_
    have he (t : Spin N) : second a b (rotateSpin (eighth hd.cd) t) = second a b t := by
      rw [second, eighth_other hd.cd hd.ac hd.ad, eighth_other hd.cd hd.bc hd.bd]
      rfl
    rw [he, second_eighth, second_eighth]
    simp only [imaginary, eighth_other hd.ab hd.ac.symm hd.bc.symm,
      eighth_other hd.ab hd.ad.symm hd.bd.symm]
  exact (hr.add hi).congr fun s => (mixed_eq a b c d s).symm

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Harmonic
end
