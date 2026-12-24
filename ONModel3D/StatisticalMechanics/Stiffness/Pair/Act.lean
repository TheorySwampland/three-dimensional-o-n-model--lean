module

public import ONModel3D.StatisticalMechanics.Stiffness.Pair.Flux
public import ONModel3D.StatisticalMechanics.Stiffness.Pair.Short
import Mathlib.Tactic.Linarith

/-! The macroscopic pairing of a potential with quadrant derivatives, a sum over
finitely many sites of expectations over the environment. It is linear in the
potential, and it is bounded by a weighted mean square near the faces of the box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Pair

open Filter MeasureTheory
open Color (shade cover)
open QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Compact (sample)
open Cut (IsWeight)
open Decouple (total)
open Mark (Axes)
open QuantumFieldTheory.SpinField.Critical (RealTest)

variable {N : ℕ+} {β : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {K : Site → SpinConfiguration N → ℝ} {D u v : Site → SpinConfiguration N → ℝ} {c : ℝ}
  {R : ℕ} {Z : Finset Site}

/-- The pairing of the potential u with the derivatives D over the sites of Z. -/
def act (E : Axes N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ) (Z : Finset Site)
    (u D : Site → SpinConfiguration N → ℝ) : ℝ :=
  (∑ x ∈ Z, ∫ η, u x η * D x η ∂(shade E ν).toMeasure) / (R:ℝ) ^ (1/2 : ℝ)

theorem act_add (hu : ∀ x ∈ Z, Integrable (fun η => u x η * D x η) (shade E ν).toMeasure)
    (hv : ∀ x ∈ Z, Integrable (fun η => v x η * D x η) (shade E ν).toMeasure) :
    act E ν R Z (fun x η => u x η + v x η) D = act E ν R Z u D + act E ν R Z v D := by
  rw [act, act, act, ← add_div, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [← integral_add (hu x hx) (hv x hx)]
  simp only [add_mul]

theorem act_const_mul (a : ℝ) : act E ν R Z (fun x η => a * u x η) D = a * act E ν R Z u D := by
  simp only [act, mul_assoc, integral_const_mul, ← Finset.mul_sum, mul_div_assoc]

theorem act_sum {ι : Type*} (s : Finset ι) {u : ι → Site → SpinConfiguration N → ℝ}
    (hu : ∀ i ∈ s, ∀ x ∈ Z, Integrable (fun η => u i x η * D x η) (shade E ν).toMeasure) :
    act E ν R Z (fun x η => ∑ i ∈ s, u i x η) D = ∑ i ∈ s, act E ν R Z (u i) D := by
  simp only [act]
  rw [← Finset.sum_div, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [← integral_finsetSum _ fun i hi => hu i hi x hx]
  simp only [Finset.sum_mul]

theorem act_congr (h : ∀ x ∈ Z, ∀ η, u x η = v x η) : act E ν R Z u D = act E ν R Z v D := by
  rw [act, act]
  congr 1
  exact Finset.sum_congr rfl fun x hx => by simp only [h x hx]

theorem act_split (p : Site → Prop) [DecidablePred p] : act E ν R Z u D =
    act E ν R (Z.filter p) u D + act E ν R (Z.filter fun x => ¬p x) u D := by
  rw [act, act, act, ← add_div, Finset.sum_filter_add_sum_filter_not]

theorem abs_act_le (h : ∑ x ∈ Z, ∫ η, |u x η * D x η| ∂(shade E ν).toMeasure ≤
    c * (R:ℝ) ^ (1/2 : ℝ)) (hR : 1 ≤ R) : |act E ν R Z u D| ≤ c := by
  have hR0 : (0:ℝ) < (R:ℝ) ^ (1/2 : ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hR) _
  rw [act, abs_div, abs_of_pos hR0, div_le_iff₀ hR0]
  exact ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun x _ => abs_integral_le_integral_abs)).trans h

/-- The pairing with the budget of the derivatives. -/
theorem IsFlux.act_le (hK : IsWeight E ν K) (h : IsFlux E ν K c R D) (hc : 0 ≤ c) (hR : 1 ≤ R)
    {A : ℝ} (hA : 0 ≤ A) (hu : ∀ x ∈ Z, MemLp (fun η => K x η * u x η) 2 (shade E ν).toMeasure)
    (hs : ∑ x ∈ Z, ∫ η, (K x η * u x η) ^ 2 ∂(shade E ν).toMeasure ≤ A * (R:ℝ) ^ 3) :
    (∀ x ∈ Z, Integrable (fun η => u x η * D x η) (shade E ν).toMeasure) ∧
      |act E ν R Z u D| ≤ √(c * A) :=
  ⟨(h.pair_le hK hc hR hA hu hs).1, abs_act_le (h.pair_le hK hc hR hA hu hs).2 hR⟩

/-- The pairing with the budget, for a potential with bounded fourth moments on a
set of a macroscopic size. -/
theorem IsFlux.act_fourth (hK : IsWeight E ν K) (ht : IsTranslationInvariant ν)
    (h : IsFlux E ν K c R D) (hc : 0 ≤ c) (hR : 1 ≤ R) {A a : ℝ} (ha : 0 ≤ a)
    (hZ : (Z.card : ℝ) ≤ a * (R:ℝ) ^ 3) (hu : ∀ x ∈ Z, MemLp (u x) 4 (shade E ν).toMeasure)
    (hs : ∀ x ∈ Z, ∫ η, u x η ^ 4 ∂(shade E ν).toMeasure ≤ A) :
    (∀ x ∈ Z, Integrable (fun η => u x η * D x η) (shade E ν).toMeasure) ∧
      |act E ν R Z u D| ≤ √(c * (a * (√(∫ η, K 0 η ^ 4 ∂(shade E ν).toMeasure) * √A))) := by
  refine h.act_le hK hc hR (by positivity) (fun x hx => (weight_fourth hK ht x (hu x hx)).1) ?_
  let k := √(∫ η, K 0 η ^ 4 ∂(shade E ν).toMeasure)
  have h1 (x : Site) (hx : x ∈ Z) : ∫ η, (K x η * u x η) ^ 2 ∂(shade E ν).toMeasure ≤ k * √A :=
    (weight_fourth hK ht x (hu x hx)).2.trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hs x hx)) (Real.sqrt_nonneg _))
  refine (Finset.sum_le_card_nsmul _ _ _ h1).trans ?_
  rw [nsmul_eq_mul]
  have h2 := mul_le_mul_of_nonneg_right hZ (by positivity : 0 ≤ k * √A)
  calc _ ≤ a * (R:ℝ) ^ 3 * (k * √A) := h2
    _ = _ := by ring

/-- The derivatives are integrable, also after multiplication with a bounded function. -/
theorem IsFlux.integrable (hK : IsWeight E ν K) (ht : IsTranslationInvariant ν)
    (h : IsFlux E ν K c R D) (x : Site) {q : SpinConfiguration N → ℝ} (hq : Measurable q) {b : ℝ}
    (hb : ∀ η, |q η| ≤ b) : Integrable (fun η => q η * D x η) (shade E ν).toMeasure := by
  have h1 : MemLp (K x) 2 (shade E ν).toMeasure :=
    (memLp_two_iff_integrable_sq (hK.measurable x).aestronglyMeasurable).mpr (hK.integrable_pow ht x 2).1
  have h2 := (h.memLp x).integrable_mul h1
  have h3 : Integrable (D x) (shade E ν).toMeasure := h2.congr (ae_of_all _ fun η => by
    simp only [Pi.mul_apply]
    exact div_mul_cancel₀ _ (zero_lt_one.trans_le (hK.one_le x η)).ne')
  exact h3.bdd_mul (c := b) hq.aestronglyMeasurable (ae_of_all _ hb)

/-- The pairing of a product with one reading of the environment is the expectation
of the macroscopic sum times this reading. -/
theorem act_eq_total {M : ℕ} {b : RealTest} {Φ : SpinConfiguration N → ℝ}
    {s : Site → SpinConfiguration N → ℝ} (hΦ : ∀ σ, Φ (cover E σ) = Φ σ)
    (hs : ∀ x σ, s x (cover E σ) = s x σ)
    (hi : ∀ x ∈ box (M * R), Integrable (fun η => sample R b x * (s x η * Φ η) * D x η)
      (shade E ν).toMeasure) :
    act E ν R (box (M * R)) (fun x η => sample R b x * (s x η * Φ η)) D =
      ∫ σ, total M R b (fun x σ => s x σ * D x (cover E σ)) σ * Φ σ ∂ν.toMeasure := by
  have hp := preserves_cover E ν
  have h1 (x : Site) (hx : x ∈ box (M * R)) :
      ∫ η, sample R b x * (s x η * Φ η) * D x η ∂(shade E ν).toMeasure =
        ∫ σ, sample R b x * (s x σ * Φ σ) * D x (cover E σ) ∂ν.toMeasure := by
    rw [Color.integral_shade E ν (G := fun η => sample R b x * (s x η * Φ η) * D x η)
      (hi x hx).aestronglyMeasurable]
    simp only [hΦ, hs]
  have h2 (x : Site) (hx : x ∈ box (M * R)) :
      Integrable (fun σ => sample R b x * (s x σ * Φ σ) * D x (cover E σ)) ν.toMeasure := by
    have := hp.integrable_comp_of_integrable (hi x hx)
    refine this.congr (ae_of_all _ fun σ => ?_)
    simp only [Function.comp, hΦ, hs]
  rw [act, Finset.sum_congr rfl h1, ← integral_finsetSum _ h2, ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  simp only [total]
  rw [div_mul_eq_mul_div, Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun x _ => by ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Pair
end
