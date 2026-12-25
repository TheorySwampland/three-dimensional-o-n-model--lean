module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy.Flux.FallPlane
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy.Flux.FallPair
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The transverse flux of even local observables is nonnegative and falls
with the dyadic scale, non-gaussianity/reconnect/prefix.md (7). It is the
average over a dyadic window of the total normal drops, which are nonnegative
and decrease with the distance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy

open MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (Configuration IsLocalL2 IsReflectionPositiveState)
open Radial (slice flux)
open Ratio (turn)

variable {κ : Site → ℝ} {l m n r : ℕ}

theorem layer_window (κ : Site → ℝ) (l : ℕ) (y : ℤ × ℤ) :
    κ (slice (2^l) y) - κ (slice (2^(l+1)) y) =
      ∑ i ∈ Finset.range (2^l), (κ (slice (2^l+i) y) - κ (slice (2^l+i+1) y)) := by
  have h := Finset.sum_range_sub' (fun i => κ (slice (2^l+i) y)) (2^l)
  simp only [← add_assoc] at h
  rw [h,add_zero,pow_succ,mul_two]

/-- The difference across a dyadic window is summable. -/
theorem window_summable
    (hs : ∀ n : ℕ, m ≤ n → Summable fun y : ℤ × ℤ => κ (slice n y) - κ (slice (n+1) y))
    (hl : m ≤ 2^l) : Summable fun y : ℤ × ℤ => κ (slice (2^l) y) - κ (slice (2^(l+1)) y) := by
  simp only [layer_window κ l]
  exact summable_sum fun i _ => hs _ (hl.trans (Nat.le_add_right _ i))

/-- The flux is the average of the total drops over a dyadic window. -/
theorem flux_window
    (hs : ∀ n : ℕ, m ≤ n → Summable fun y : ℤ × ℤ => κ (slice n y) - κ (slice (n+1) y))
    (hl : m ≤ 2^l) : flux κ l = (∑ i ∈ Finset.range (2^l),
      ∑' y : ℤ × ℤ, (κ (slice (2^l+i) y) - κ (slice (2^l+i+1) y))) / 2^l := by
  rw [flux,← Summable.tsum_finsetSum fun i _ => hs _ (hl.trans (Nat.le_add_right _ i))]
  simp only [layer_window κ l]

/-- Nonnegative decreasing drops give nonnegative decreasing fluxes. -/
theorem flux_of_drop
    (hs : ∀ n : ℕ, m ≤ n → Summable fun y : ℤ × ℤ => κ (slice n y) - κ (slice (n+1) y))
    (h₀ : ∀ n : ℕ, m ≤ n → 0 ≤ ∑' y : ℤ × ℤ, (κ (slice n y) - κ (slice (n+1) y)))
    (h₁ : ∀ n : ℕ, m ≤ n → ∑' y : ℤ × ℤ, (κ (slice (n+1) y) - κ (slice (n+2) y)) ≤
      ∑' y : ℤ × ℤ, (κ (slice n y) - κ (slice (n+1) y)))
    (hl : m ≤ 2^l) : 0 ≤ flux κ l ∧ flux κ (l+1) ≤ flux κ l := by
  let a (n : ℕ) : ℝ := ∑' y : ℤ × ℤ, (κ (slice n y) - κ (slice (n+1) y))
  have ha {p q : ℕ} (hp : m ≤ p) (hq : p ≤ q) : a q ≤ a p := by
    induction q, hq using Nat.le_induction with
    | base => exact le_rfl
    | succ q hq ih => exact (h₁ q (hp.trans hq)).trans ih
  have hl' : m ≤ 2^(l+1) := hl.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ l))
  have hd (k : ℕ) (b : ℝ) : (∑ _i ∈ Finset.range (2^k), b) / (2:ℝ)^k = b := by
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
    field_simp
  rw [flux_window hs hl,flux_window hs hl']
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun i _ => h₀ _ (hl.trans (Nat.le_add_right _ i)))
      (by positivity)
  · have hu : (∑ i ∈ Finset.range (2^(l+1)), a (2^(l+1)+i)) / (2:ℝ)^(l+1) ≤ a (2^(l+1)) := by
      rw [← hd (l+1) (a (2^(l+1)))]
      gcongr with i
      exact ha hl' (Nat.le_add_right _ i)
    have hv : a (2^(l+1)) ≤ (∑ i ∈ Finset.range (2^l), a (2^l+i)) / (2:ℝ)^l := by
      rw [← hd l (a (2^(l+1)))]
      gcongr with i hi
      refine ha (hl.trans (Nat.le_add_right _ i)) ?_
      have := Finset.mem_range.mp hi
      rw [pow_succ]
      omega
    exact hu.trans hv

variable {S : Type} [MeasurableSpace S] {μ : Measure (Configuration S)} [IsProbabilityMeasure μ]
  {ι : Type*} [Fintype ι] {F : ι → Configuration S → ℝ}

/-- The flux of even local observables is nonnegative and falls with the scale. -/
theorem flux_fall (hμ : IsReflectionPositiveState μ)
    (hF : ∀ c, IsLocalL2 μ (box r : Set Site) (F c)) (eF : ∀ c σ, F c (σ ∘ turn) = F c σ)
    (hs : ∀ n : ℕ, 2*r ≤ n → Summable fun y : ℤ × ℤ =>
      cross μ F F (slice n y) - cross μ F F (slice (n+1) y))
    (hl : 2*r ≤ 2^l) :
    0 ≤ flux (cross μ F F) l ∧ flux (cross μ F F) (l+1) ≤ flux (cross μ F F) l := by
  refine flux_of_drop hs (fun n hn => total_nonneg (hs n hn) fun T => (form_fall hμ hF eF hn T).1)
    (fun n hn => ?_) hl
  have h₁ := hs n hn
  have h₂ := hs (n+1) (hn.trans (Nat.le_succ n))
  have h := total_nonneg (h₁.sub h₂) fun T => (form_fall hμ hF eF hn T).2
  rw [h₁.tsum_sub h₂] at h
  exact sub_nonneg.mp h

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy
end
