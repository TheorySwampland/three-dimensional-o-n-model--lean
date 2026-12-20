module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ChargeCross

/-! The zero-order two-charge estimate on the finite graph implies
the labelled moment inequality in os/angular.md (2). Each charge
assignment is bounded before taking the average over all signs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory StatisticalMechanics.PhaseDiagram
open Charge (axisSum source_add_conj integral_axisSum_mul)
open scoped ComplexOrder ComplexConjugate

namespace AngularCharge

variable {N : ℕ+} {T I : Type} [Fintype T] [Fintype I] [DecidableEq I]
  {i j : Fin N}

theorem average_assignment (i j : Fin N) (ρ : ProbabilityMeasure (T → Spin N))
    (C : I → T → ℝ) {B : ℝ}
    (h : ∀ b : I → Bool,
      (∫ η, ∏ a, signedSource i j (C a) (b a) η ∂ρ.toMeasure).re ≤ B) :
    (∫ η, ∏ a, axisSum i (C a) η ∂ρ.toMeasure) ≤ B := by
  let Z (b : I → Bool) (η : T → Spin N) := ∏ a, signedSource i j (C a) (b a) η
  have hi (b : I → Bool) : Integrable (Z b) ρ.toMeasure := by
    apply Continuous.integrable_of_hasCompactSupport _ (.of_compactSpace _)
    refine continuous_finsetProd _ fun a _ => ?_
    unfold signedSource
    cases b a
    · exact Complex.continuous_conj.comp (Charge.continuous_source i j (C a))
    · exact Charge.continuous_source i j (C a)
  have he (η : T → Spin N) :
      ∑ b : I → Bool, Z b η = ↑((2:ℝ)^(Fintype.card I) * ∏ a, axisSum i (C a) η) := by
    unfold Z
    rw [← Fintype.prod_sum (fun a b => signedSource i j (C a) b η)]
    have hsum (a : I) : ∑ b, signedSource i j (C a) b η = ↑(2 * axisSum i (C a) η) := by
      rw [Fintype.sum_bool]
      exact source_add_conj i j (C a) η
    simp only [hsum,← Complex.ofReal_prod,Finset.prod_mul_distrib,Finset.prod_const,
      Finset.card_univ]
  have hsum := Finset.sum_le_card_nsmul Finset.univ
    (fun b => (∫ η, Z b η ∂ρ.toMeasure).re) B (fun b _ => h b)
  rw [← Complex.re_sum,← integral_finsetSum _ (fun b _ => hi b)] at hsum
  simp only [he,integral_complex_ofReal,Complex.ofReal_re,integral_const_mul,
    Finset.card_univ,Fintype.card_fun,Fintype.card_bool,nsmul_eq_mul,Nat.cast_pow,
    Nat.cast_ofNat] at hsum
  exact le_of_mul_le_mul_left hsum (by positivity)

variable [AddCommGroup T] {β : ℝ} {π : Site →+ T}

theorem assignment_le (h : i ≠ j) (hb : 0 ≤ β)
    (hp : Charge.HasPairBound (torusLaw N β π) i j)
    {C : I → T → ℝ} (hC : ∀ a, 0 ≤ C a) {d : I → ℝ} (hd : ∀ a, 0 < d a)
    (b : I → Bool) :
    (∫ η, ∏ a, signedSource i j (C a) (b a) η ∂(torusLaw N β π).toMeasure).re ≤
      Real.exp (offDiagonal d (fun a c => ∫ η, axisSum i (C a) η * axisSum i (C c) η
        ∂(torusLaw N β π).toMeasure)) / ∏ a, d a := by
  let S := Finset.univ.filter fun a => b a = true
  let K (a c : I) := ∫ η, axisSum i (C a) η * axisSum i (C c) η
    ∂(torusLaw N β π).toMeasure
  have hK (a c) : 0 ≤ K a c := torus_axis_pair_nonneg h hb π (hC a) (hC c)
  have hs (a c) : K a c = K c a :=
    integral_congr_ae (Filter.Eventually.of_forall fun _ => mul_comm _ _)
  have hcross := cross_le_offDiagonal S hK hs (fun a => (hd a).le)
  have hpos (U : Finset I) := collectSource_nonneg U hC (fun a => (hd a).le)
  have hh := hp _ _ (hpos S) (hpos Sᶜ)
  rw [← integral_axisSum_mul,axisSum_collect_pair] at hh
  have hslot := torus_prod_le_exp hb π
    (fun a η => (d a:ℂ) * signedSource i j (C a) (b a) η)
    (fun a => (signedSource_series h (hC a) (b a)).scale (hd a).le)
  simp only [Finset.prod_mul_distrib,← Complex.ofReal_prod,integral_const_mul,
    signedSource_sum] at hslot
  have hreal := (Complex.le_def.mp hslot).1
  rw [Complex.re_ofReal_mul] at hreal
  rw [le_div_iff₀ (Finset.prod_pos fun a _ => hd a),mul_comm]
  exact hreal.trans (hh.trans (Real.exp_le_exp.mpr hcross))

end AngularCharge

/-- From one pair of internal coordinates to all mixed labels and
signed real sources. Slot labels and site images can coincide. -/
theorem Charge.HasPairBound.finiteSourceEstimate {N : ℕ+} {i j : Fin N}
    {T : Type} [Fintype T] [AddCommGroup T] {β : ℝ} {π : Site →+ T}
    (hp : Charge.HasPairBound (torusLaw N β π) i j) (h : i ≠ j) (hb : 0 ≤ β) :
    FiniteSourceEstimate (torusLaw N β π) i := by
  intro I inst dec l c C d hc hd
  have hC : ∀ a, 0 ≤ C a := fun a x => (abs_nonneg _).trans (hc a x)
  refine (AngularCharge.torus_mixed_le_axis h hb π l c C hc).trans ?_
  exact AngularCharge.average_assignment i j _ C (AngularCharge.assignment_le h hb hp hC hd)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
