module

public import ONModel3D.StatisticalMechanics.Stiffness.Decouple.Gain
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! In every ordered phase whose two colours have the same positive mean, the
pairing of two macroscopic sources is insensitive to single spins, and in the
pairing with an insensitive reading the velocity times the quadrant derivative of
a conditional mean may be replaced by the derivative under the actual rotation,
continuity/scalar-variance/physical.md (1). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Decouple

open Filter MeasureTheory
open Color
open QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Compact (Source sample)
open Mark (Axes)
open QuantumFieldTheory.SpinField.Critical (RealTest)
open Walk (speed)
open scoped InnerProductSpace Topology

variable {N : ℕ+} {β : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- The pairing of two sources at all scales is an insensitive reading. -/
theorem isInsensitive_pairing (hβ : 0 < β) (hν : IsPhase β ν) (ha : IsAligned E ν) {L : ℕ}
    {P Q : ℕ → Finset Site} {f g : ℕ → Site → ℝ} (hf : ∀ R, 1 ≤ R → Source L R (P R) (f R))
    (hg : ∀ R, 1 ≤ R → Source L R (Q R) (g R)) :
    IsInsensitive E ν fun R => pairing β E R (P R) (Q R) (f R) (g R) where
  measurable R := measurable_pairing hβ R _ _ _ _
  environment R σ := by simp only [pairing, amplitude_p_cover]
  bounded R := ⟨(∑ x ∈ P R, ∑ y ∈ Q R, |f R x * g R y|) / (R:ℝ) ^ 5, fun σ => by
    change |couple β (Local.axisP E) (P R) (Q R) (f R) (g R) σ / (R:ℝ) ^ 5| ≤ _
    rw [abs_div, abs_of_nonneg (by positivity : (0:ℝ) ≤ (R:ℝ) ^ 5)]
    exact div_le_div_of_nonneg_right (abs_couple_le hβ.le _ _ _ _ _ σ) (by positivity)⟩
  moment q hq := by
    have hm : q ≤ ⌈q⌉₊ := Nat.le_ceil q
    have hm1 : 1 ≤ ⌈q⌉₊ := by exact_mod_cast hq.trans hm
    obtain ⟨C, -, hC⟩ := exists_pairing_moment hβ hν ha L hm1
    exact ⟨1 + C, fun R hR => (integral_rpow_le (measurable_pairing hβ R _ _ _ _)
      (abs_pairing_le_card hβ (hf R hR) (hg R hR) hR) (by linarith) hm).trans
        (add_le_add_right (hC R hR _ _ _ _ (hf R hR) (hg R hR)) 1)⟩
  change M q hq := by
    obtain ⟨δ, hδ, C, hC⟩ := sensitivity hβ hν ha L M q hq
    exact ⟨δ, hδ, C, fun R hR => hC R hR _ _ _ _ (hf R hR) (hg R hR)⟩

theorem integral_total {M R : ℕ} (g : RealTest) {F : Site → SpinConfiguration N → ℝ}
    {Ψ : SpinConfiguration N → ℝ} (hF : ∀ x ∈ box (M * R), Integrable (F x) ν.toMeasure)
    (hΨ : Measurable Ψ) {B : ℝ} (hB : ∀ σ, |Ψ σ| ≤ B) :
    ∫ σ, total M R g F σ * Ψ σ ∂ν.toMeasure =
      (∑ x ∈ box (M * R), sample R g x * ∫ σ, F x σ * Ψ σ ∂ν.toMeasure) / (R:ℝ) ^ (1/2 : ℝ) := by
  have e : (fun σ => total M R g F σ * Ψ σ) = fun σ =>
      (∑ x ∈ box (M * R), sample R g x * (F x σ * Ψ σ)) / (R:ℝ) ^ (1/2 : ℝ) := by
    funext σ
    rw [total, div_mul_eq_mul_div, Finset.sum_mul]
    exact congrArg (· / _) (Finset.sum_congr rfl fun x _ => mul_assoc _ _ _)
  rw [e, integral_div, integral_finsetSum _ fun x hx =>
    ((hF x hx).mul_bdd hΨ.aestronglyMeasurable (.of_forall hB)).const_mul _]
  simp only [integral_const_mul]

/-- continuity/scalar-variance/physical.md (1) in an aligned phase. -/
theorem physical (hβ : 0 < β) (hν : IsPhase β ν) (ha : IsAligned E ν) : Physical β E ν := by
  intro p hp H V D hP Ψ hΨ M g hg
  let q := p.conjExponent
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  have hp0 : 0 < p := hpq.pos
  have hq0 : 0 < q := hpq.symm.pos
  have hq : 1 ≤ q := hpq.symm.lt.le
  obtain ⟨δ, hδ, C, hC⟩ := hΨ.change (M + 2) q hq
  let κ := min δ 1
  have hκ : 0 < κ := lt_min hδ one_pos
  let θ := p * (κ / (2 * q))
  have hθ : 0 < θ := by positivity
  have hθp : θ / p < κ / q := by
    have e : θ / p = κ / q / 2 := by simp only [θ]; field_simp
    rw [e]
    exact half_lt_self (by positivity)
  have h0 : (0:ℝ) / p < δ / q := by
    rw [zero_div]
    positivity
  have h1 : θ / p < δ / q := hθp.trans_le (div_le_div_of_nonneg_right (min_le_left _ _) hq0.le)
  have h2 : θ / p < 1 / q := hθp.trans_le (div_le_div_of_nonneg_right (min_le_right _ _) hq0.le)
  obtain ⟨G, -, hG⟩ := Compact.exists_sample_le g
  have hL {M' : ℕ} (hM : M' ≤ M + 1) :
      IsLight ν q δ M' fun R x σ => Ψ R σ - blur x (Ψ R) σ := by
    have h := isLight_blur hΨ hq hC hM 0 fun h x hx => by
      rw [add_zero]
      exact box_subset (by omega) hx
    simpa only [add_zero] using h
  have tW := tendsto_product hpq h0 hP.quadrant (hL (Nat.le_succ M))
  have tV := tendsto_product hpq h0 hP.actual (hL (Nat.le_succ M))
  have t1 (i : Fin 3) := tendsto_product hpq h2 (hP.shared θ hθ i)
    (isLight_step hΨ hq g i (M + 1))
  have t2 (i : Fin 3) := tendsto_product hpq h1 (hP.shared θ hθ i) (hL le_rfl)
  have t3 (i : Fin 3) := tendsto_product hpq h1 (hP.shared θ hθ i)
    (isLight_blur hΨ hq hC le_rfl (stride i) fun h x hx => add_mem_box h hx i)
  have hlim := ((tW.const_mul G).add (tV.const_mul G)).add
    ((tendsto_finsetSum Finset.univ fun i _ =>
      ((t1 i).add ((t2 i).const_mul G)).add ((t3 i).const_mul G)).const_mul β)
  simp only [mul_zero, add_zero, Finset.sum_const_zero] at hlim
  refine squeeze_zero_norm' ?_ hlim
  obtain ⟨C₁, hC₁⟩ := hP.quadrant M
  filter_upwards [hP.rotation, hP.gradient, hC₁, eventually_ge_atTop 1] with R hH hD hW hR
  obtain ⟨B, hB⟩ := hΨ.bounded R
  have hWi (x) (hx : x ∈ box (M * R)) :
      Integrable (fun σ => speed β E x σ * D R x (cover E σ)) ν.toMeasure :=
    (hW.1 x hx).integrable (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le)
  have hnm : M * R + 1 ≤ (M + 1) * R := by nlinarith
  have h3 := abs_sum_difference_le hβ hν ha hH hD (hΨ.measurable R) hB (hΨ.environment R) hWi
    (fun x hx => sample_outside hg hR hx) (hG R) hnm
  rw [integral_total g hWi (hΨ.measurable R) hB,
    integral_total g (fun x _ => integrable_spin (hH.continuous_deriv x)) (hΨ.measurable R) hB,
    ← sub_div, ← Finset.sum_sub_distrib, Real.norm_eq_abs, abs_div,
    abs_of_nonneg (by positivity : (0:ℝ) ≤ (R:ℝ) ^ (1/2 : ℝ))]
  simp only [← mul_sub]
  refine (div_le_div_of_nonneg_right h3 (by positivity)).trans_eq ?_
  simp only [add_div, mul_div_assoc, Finset.sum_div]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Decouple
end
