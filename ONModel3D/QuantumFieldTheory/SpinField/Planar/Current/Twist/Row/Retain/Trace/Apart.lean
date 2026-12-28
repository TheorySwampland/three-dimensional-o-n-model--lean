module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Trace.Cleave
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Trace.Pay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Trace.Collide

/-! Combine the separated tuples with the collision estimate.
Both bounds are on the same fixed ball. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm

open MeasureTheory NonGaussian Bridge Bridge.Arm Bridge.Chain Relative
open Relative.Probe (frame)
open Relative.Weak (Spaced)
open Threshold (axial)
open StatisticalMechanics.PhaseDiagram XY
open scoped ENNReal

open Adaptive (around lapse padUnit tupleCost)
open Long.Cone.Calm (padUnit_pos tupleCost_nonneg)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

open scoped Classical in
/-- The tuples of marks on a chosen set of good sites with at most n sites. -/
theorem apart (hν : IsFreeBoundaryState betaChi ν) {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ < 3)
    (m : ℕ) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ {D : ℕ} {C : ℝ}, 0 < D → 0 < C → ∀ {S : Arrival} {v : ℕ} {r : S.I → ℝ},
      Indexed S → frame S.o v ⊆ domain S → Comparable ν S v → ∀ {Pool P : Set S.I} {Ball : Finset S.I} {u : S.I} {τ : S.I → ℝ≥0∞}
      {φ lam : S.I → ℝ} {ω R : ℝ} {ℓ j n ic nc : ℕ} {o : Site}, 0 ≤ lam →
      (∀ b, τ b ≠ 0 → Priced ν ρ (m+2) D C S v Pool b ℓ j (lam b/16)) → (∀ x ∈ P, x ∈ Pool) →
      0 ≤ r → r ≤ S.q → S.q ≤ 1 → 0 < ℓ → 0 < R → 0 ≤ φ → 0 ≤ ω → (∀ x, φ x ≤ ω) →
      GoodPads ν S v r (Finset.univ.filter (· ∈ P)) (axisPad ν S r j) j →
      (∀ x ∈ P, R ≤ around S.graph (ring S j) r x) → (∀ x ∈ P, x ∈ Ball) →
      (Finset.univ.filter (· ∈ P)).card ≤ n → D*ℓ + 2*ℓ ≤ 2^ic →
      (∀ z ∈ Ball, z ∈ S.panel v ∧ ring S j z ⊆ S.panel v) →
      (∀ y ∈ Ball, (S.loc y) ∈ block o (ic+nc)) →
      ∑ b, τ b * ENNReal.ofReal (∑ t : Fin (m+2) → S.I, (∏ k, P.indicator φ (t k)) *
          ∫ h, ((List.ofFn t).map fun x => lapse r x h).prod
            ∂Marked.law S.graph r u b) ≤
        (∑ b, τ b * ENNReal.ofReal (lam b)) * ENNReal.ofReal (ω^(m+2) * (4^(m+2) / axial ν (2^j) *
            tupleCost ν ρ (m+2) ℓ j C) * owedBall ν ρ C' S r Ball u j (padUnit ν ρ j C) R m n) +
          ENNReal.ofReal (ω^(m+2)) * ∑ b, τ b * ∫⁻ h, (((((m+1:ℕ):ℝ≥0∞)+1)^2 +
            (((m+1:ℕ):ℝ≥0∞)+1)) * (27 * cellMax S o ic nc (h 0)) *
              (∑ x ∈ Ball, ENNReal.ofReal (S.q x - h 0 x))^(m+1))
                ∂Marked.law S.graph r u b := by
  obtain ⟨C',hC',hcl⟩ := cleave hν hρ hρ' m
  refine ⟨C',hC',?_⟩
  intro D C hD hC S v r hi hf hcmp Pool P Ball u τ φ lam ω R ℓ j n ic nc o hlam hT hPool hr0 hrq hq1 hℓ0 hR hφ hω hφω hpads hring hball
    hn hic hpanel hblock
  set G := S.graph
  set A := Finset.univ.filter (· ∈ P)
  have hAB : A ⊆ Ball := fun x hx => hball x (Finset.mem_filter.mp hx).2
  have hw : 0 ≤ P.indicator φ := fun y => Set.indicator_nonneg (fun y _ => hφ y) y
  have hwA : ∀ x ∈ A, P.indicator φ x ≤ ω := fun x _ => by
    by_cases hx : x ∈ P
    · rw [Set.indicator_of_mem hx]; exact hφω x
    · rw [Set.indicator_of_notMem hx]; exact hω
  have hw0 : ∀ x, x ∉ A → P.indicator φ x = 0 := fun x hx =>
    Set.indicator_of_notMem (fun h => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)) _
  have hκ : 0 ≤ ω^(m+2) * (4^(m+2) / axial ν (2^j) * tupleCost ν ρ (m+2) ℓ j C) :=
    mul_nonneg (pow_nonneg hω _) (mul_nonneg (div_nonneg (by positivity)
      (Threshold.axial_nonneg hν _)) (tupleCost_nonneg hν ρ _ _ _ hC))
  have hb (b : S.I) (hτb : τ b ≠ 0) : ENNReal.ofReal (∑ t : Fin (m+2) → S.I, (∏ k, P.indicator φ (t k)) *
      ∫ h, ((List.ofFn t).map fun x => lapse r x h).prod ∂Marked.law G r u b) ≤
      ENNReal.ofReal (lam b) * ENNReal.ofReal (ω^(m+2) * (4^(m+2) / axial ν (2^j) *
        tupleCost ν ρ (m+2) ℓ j C) * owedBall ν ρ C' S r Ball u j (padUnit ν ρ j C) R m n) +
      ENNReal.ofReal (ω^(m+2)) * ∫⁻ h, (((((m+1:ℕ):ℝ≥0∞)+1)^2 + (((m+1:ℕ):ℝ≥0∞)+1)) *
        (27 * cellMax S o ic nc (h 0)) * (∑ x ∈ Ball, ENNReal.ofReal (S.q x - h 0 x))^(m+1))
          ∂Marked.law G r u b := by
    refine (hcl hC hi hf hcmp (A := A) (P := Ball) (b := b) (u := u) (f := axisPad ν S r j) (ℓ := ℓ) (i := j)
      (hlam b) (hT b hτb) (fun x hx => hPool x (Finset.mem_filter.mp hx).2) hr0 hrq hq1 hpads hR (fun x hx => hring x (Finset.mem_filter.mp hx).2) hAB
      (fun z hz => hpanel z (hAB hz)) hw hω hwA
      hw0).trans (add_le_add ?_ ?_)
    · rw [← ENNReal.ofReal_mul (hlam b)]
      refine ENNReal.ofReal_le_ofReal ?_
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (owed_le (ρ := ρ) (S := S) hν hC'.le hr0 hAB hn u j
        (padUnit_pos hν ρ j hC) hR m) hκ) (hlam b)
      exact (le_of_eq (by ring)).trans this
    · refine mul_le_mul' le_rfl ?_
      rw [← lintegral_finsetSum _ fun t _ => Finset.measurable_prod _ fun k _ =>
        (show Measurable fun h : History S.I => S.q (t k) - h 0 (t k) by fun_prop).ennreal_ofReal]
      refine lintegral_mono_ae ?_
      filter_upwards [Marked.law_bound G u b hr0] with h hh
      exact collide (S := S) (hh.2.trans hrq) hq1 hℓ0 hD hic hblock b (m+1)
  refine (Finset.sum_le_sum fun b _ => show _ ≤ τ b * (ENNReal.ofReal (lam b) *
    ENNReal.ofReal (ω^(m+2) * (4^(m+2) / axial ν (2^j) * tupleCost ν ρ (m+2) ℓ j C) *
      owedBall ν ρ C' S r Ball u j (padUnit ν ρ j C) R m n) + ENNReal.ofReal (ω^(m+2)) * _) from by
    by_cases hτb : τ b = 0
    · rw [hτb,zero_mul,zero_mul]
    · exact mul_le_mul' le_rfl (hb b hτb)).trans_eq ?_
  simp only [mul_add,Finset.sum_add_distrib,Finset.sum_mul]
  refine congrArg₂ _ (Finset.sum_congr rfl fun b _ => by ring) ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm
end
