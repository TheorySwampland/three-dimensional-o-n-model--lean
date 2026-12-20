module

public import ONModel3D.StatisticalMechanics.LayerBridge.Lower
public import ONModel3D.StatisticalMechanics.LayerBridge.Speed
import ONModel3D.StatisticalMechanics.LayerBridge.Jensen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The cost assigned to a single endpoint is half the reverse relative
entropy of the stationary row law against the conditional middle row of
a bridge returning to that endpoint. The integer r counts the extra links
beyond the first. See ising-ii/lateral.md, lines 34–55 and 68–79. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge

open Filter MeasureTheory
open scoped Topology

open Prism LayerChain

variable {N : ℕ+} (D : Stack N) (hβ : 0 ≤ D.β)

def middleDensity (r : ℕ) (x : D.Row) : C(D.Row,ℝ) :=
  let A := spin N D.B hβ
  ⟨fun y => (power A r x y)^2 / power A (2*r+1) x x,
    ((power A r x).continuous.pow 2).div_const _⟩

theorem middleDensity_pos (r : ℕ) (x y : D.Row) : 0 < middleDensity D hβ r x y :=
  div_pos (pow_pos (power_pos _ _ _ _) _) (power_pos _ _ _ _)

theorem integral_middleDensity (r : ℕ) (x : D.Row) :
    (∫ y, middleDensity D hβ r x y ∂reference N D.B) = 1 := by
  let A := spin N D.B hβ
  change (∫ y, (power A r x y)^2 / power A (2*r+1) x x ∂A.ρ) = 1
  rw [integral_div,← power_diagonal,div_self (power_pos _ _ _ _).ne']

def endpoint (r : ℕ) : C(D.Row,ℝ) :=
  let A := spin N D.B hβ
  ⟨fun x => Real.log (power A (2*r+1) x x) / 2 - meanLog D (power A r x) +
    meanLog D D.marginal / 2, by
      have hd : Continuous (fun x => Real.log (power A (2*r+1) x x)) :=
        ((continuous_power A _).comp (continuous_id.prodMk continuous_id)).log
          fun x => (power_pos A _ x x).ne'
      have hm : Continuous (fun x => meanLog D (power A r x)) := by
        have hc := ((continuous_power A r).log fun p => (power_pos A _ p.1 p.2).ne').mul
          (D.marginal.continuous.comp continuous_snd)
        simpa only [meanLog,Measure.restrict_univ] using
          continuous_parametric_integral_of_continuous (μ := reference N D.B)
            (f := fun x y => Real.log (power A r x y) * D.marginal y) hc isCompact_univ
      exact (((hd.div_const _).sub hm).add continuous_const)⟩

theorem endpoint_apply (r : ℕ) (x : D.Row) :
    endpoint D hβ r x = Real.log (power (spin N D.B hβ) (2*r+1) x x) / 2 -
      meanLog D (power (spin N D.B hβ) r x) + meanLog D D.marginal / 2 := rfl

theorem endpoint_eq (r : ℕ) (x : D.Row) :
    2 * endpoint D hβ r x =
      ∫ y, (Real.log (D.marginal y) - Real.log (middleDensity D hβ r x y)) *
        D.marginal y ∂reference N D.B := by
  let A := spin N D.B hβ
  have hi (f : C(D.Row,ℝ)) (hf : ∀ y,0 < f y) :
      Integrable (fun y => Real.log (f y) * D.marginal y) (reference N D.B) :=
    ((f.continuous.log fun y => (hf y).ne').mul D.marginal.continuous).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have he (y : D.Row) :
      (Real.log (D.marginal y) - Real.log (middleDensity D hβ r x y)) * D.marginal y =
        Real.log (D.marginal y) * D.marginal y -
        2 * (Real.log (power A r x y) * D.marginal y) +
        Real.log (power A (2*r+1) x x) * D.marginal y := by
    rw [show middleDensity D hβ r x y = (power A r x y)^2 / power A (2*r+1) x x from rfl,
      Real.log_div (pow_pos (power_pos _ _ _ _) 2).ne' (power_pos _ _ _ _).ne',
      Real.log_pow,Nat.cast_ofNat]
    ring
  have h₁ := hi D.marginal D.marginal_pos
  have h₂ := (hi (power A r x) (power_pos A r x)).const_mul 2
  have h₃ := D.marginal.continuous.integrable_of_hasCompactSupport (μ := reference N D.B)
    (.of_compactSpace _)
  have hz : (∫ y, D.marginal y ∂reference N D.B) = 1 :=
    integral_windowDensity_one (resamplesWindow_of_gibbs D.gibbs _)
  simp_rw [he]
  rw [integral_add (h₁.sub' h₂) (h₃.const_mul _),integral_sub h₁ h₂,
    integral_const_mul,integral_const_mul,hz,endpoint_apply]
  unfold meanLog A
  ring

theorem endpoint_nonneg (r : ℕ) (x : D.Row) : 0 ≤ endpoint D hβ r x := by
  have he := log_integral_ge (reference N D.B) D.marginal (middleDensity D hβ r x)
    D.marginal_pos (middleDensity_pos D hβ r x)
    (integral_windowDensity_one (resamplesWindow_of_gibbs D.gibbs _))
  rw [integral_middleDensity,Real.log_one] at he
  have heq : -(2 * endpoint D hβ r x) = ∫ y, D.marginal y *
      (Real.log (middleDensity D hβ r x y) - Real.log (D.marginal y)) ∂reference N D.B := by
    rw [endpoint_eq,← integral_neg]
    exact integral_congr_ae (ae_of_all _ fun _ => by ring)
  linarith only [heq,he]

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge
end
