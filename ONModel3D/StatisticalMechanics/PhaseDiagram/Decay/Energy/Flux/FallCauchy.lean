module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy.Flux.FallStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The Cauchy inequality for the loss of transverse flux between two dyadic
scales, non-gaussianity/reconnect/prefix.md (7). The monotonicity of the flux
of every real combination of two families gives a nonnegative quadratic. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy

open MeasureTheory ProbabilityTheory
open QFTInfra.LatticeMaximalCorrelation (Configuration IsLocalL2 IsReflectionPositiveState
  mem_shift shift_add shift_smul sq_le_of_quadratic)
open Radial (slice flux)
open Ratio (turn)

variable {S : Type} [MeasurableSpace S] {μ : Measure (Configuration S)} [IsProbabilityMeasure μ]
  {ι : Type*} [Fintype ι] {F G : ι → Configuration S → ℝ} {l r : ℕ}

/-- The covariance of a combination of two families. -/
theorem cross_combine (hμ : IsReflectionPositiveState μ) (hF : ∀ c, MemLp (F c) 2 μ)
    (hG : ∀ c, MemLp (G c) 2 μ) (t : ℝ) (x : Site) :
    cross μ (fun c => t • G c + F c) (fun c => t • G c + F c) x =
      t * t * cross μ G G x + t * (cross μ F G x + cross μ G F x) + cross μ F F x := by
  simp only [cross,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hf := mem_shift hμ x (hF c)
  have hg := mem_shift hμ x (hG c)
  rw [shift_add,shift_smul,
    covariance_add_left ((hG c).const_smul t) (hF c) ((hg.const_smul t).add hf),
    covariance_add_right ((hG c).const_smul t) (hg.const_smul t) hf,
    covariance_add_right (hF c) (hg.const_smul t) hf]
  simp only [covariance_smul_left,covariance_smul_right]
  ring

omit [IsProbabilityMeasure μ] in
/-- The two mixed fluxes agree. -/
theorem flux_swap (hμ : IsReflectionPositiveState μ) (hF : ∀ c, MemLp (F c) 2 μ)
    (hG : ∀ c, MemLp (G c) 2 μ) (eF : ∀ c σ, F c (σ ∘ turn) = F c σ)
    (eG : ∀ c σ, G c (σ ∘ turn) = G c σ) (l : ℕ) :
    flux (cross μ G F) l = flux (cross μ F G) l := by
  simp only [flux,cross_swap hμ hF hG eF eG]
  congr 1
  exact (Equiv.neg (ℤ × ℤ)).tsum_eq fun y =>
    cross μ F G (slice (2^l) y) - cross μ F G (slice (2^(l+1)) y)

/-- The loss of the mixed flux is bounded by the losses of the two fluxes. -/
theorem flux_cauchy (hμ : IsReflectionPositiveState μ)
    (hF : ∀ c, IsLocalL2 μ (box r : Set Site) (F c)) (eF : ∀ c σ, F c (σ ∘ turn) = F c σ)
    (hG : ∀ c, IsLocalL2 μ (box r : Set Site) (G c)) (eG : ∀ c σ, G c (σ ∘ turn) = G c σ)
    (sF : ∀ n : ℕ, 2*r ≤ n → Summable fun y : ℤ × ℤ =>
      cross μ F F (slice n y) - cross μ F F (slice (n+1) y))
    (sM : ∀ n : ℕ, 2*r ≤ n → Summable fun y : ℤ × ℤ =>
      cross μ F G (slice n y) - cross μ F G (slice (n+1) y))
    (sG : ∀ n : ℕ, 2*r ≤ n → Summable fun y : ℤ × ℤ =>
      cross μ G G (slice n y) - cross μ G G (slice (n+1) y))
    (hl : 2*r ≤ 2^l) :
    (flux (cross μ F G) l - flux (cross μ F G) (l+1))^2 ≤
      (flux (cross μ F F) l - flux (cross μ F F) (l+1)) *
        (flux (cross μ G G) l - flux (cross μ G G) (l+1)) := by
  have mF (c : ι) := (hF c).memLp
  have mG (c : ι) := (hG c).memLp
  have sM' (n : ℕ) (hn : 2*r ≤ n) : Summable fun y : ℤ × ℤ =>
      cross μ G F (slice n y) - cross μ G F (slice (n+1) y) := by
    simp only [cross_swap hμ mF mG eF eG]
    exact (Equiv.neg (ℤ × ℤ)).summable_iff.mpr (sM n hn)
  have hc (t : ℝ) (p q : Site) :
      cross μ (fun c => t • G c + F c) (fun c => t • G c + F c) p -
          cross μ (fun c => t • G c + F c) (fun c => t • G c + F c) q =
        t * t * (cross μ G G p - cross μ G G q) +
          t * ((cross μ F G p - cross μ F G q) + (cross μ G F p - cross μ G F q)) +
          (cross μ F F p - cross μ F F q) := by
    simp only [cross_combine hμ mF mG]
    ring
  have hx (t : ℝ) {k : ℕ} (hk : 2*r ≤ 2^k) :
      flux (cross μ (fun c => t • G c + F c) (fun c => t • G c + F c)) k =
        t * t * flux (cross μ G G) k + t * (2 * flux (cross μ F G) k) + flux (cross μ F F) k := by
    have h₁ := window_summable sG hk
    have h₂ := window_summable sM hk
    have h₃ := window_summable sM' hk
    have h₄ := window_summable sF hk
    have hw := flux_swap hμ mF mG eF eG k
    rw [two_mul]
    nth_rw 2 [← hw]
    simp only [flux,hc]
    rw [((h₁.mul_left (t*t)).add ((h₂.add h₃).mul_left t)).tsum_add h₄,
      (h₁.mul_left (t*t)).tsum_add ((h₂.add h₃).mul_left t),tsum_mul_left,tsum_mul_left,
      h₂.tsum_add h₃]
    ring
  have hl' : 2*r ≤ 2^(l+1) := hl.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ l))
  rw [mul_comm]
  refine sq_le_of_quadratic fun t => ?_
  have h := (flux_fall (F := fun c => t • G c + F c) hμ (fun c => ((hG c).smul t).add (hF c))
    (fun c σ => by simp only [Pi.add_apply,Pi.smul_apply,eF,eG]) (fun n hn => by
      simp only [hc]
      exact (((sG n hn).mul_left (t*t)).add (((sM n hn).add (sM' n hn)).mul_left t)).add (sF n hn))
    hl).2
  rw [hx t hl,hx t hl'] at h
  linarith only [h]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy
end
