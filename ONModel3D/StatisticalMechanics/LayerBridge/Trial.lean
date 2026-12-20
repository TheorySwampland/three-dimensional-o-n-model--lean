module

public import ONModel3D.StatisticalMechanics.LayerChain.Transition
public import ONModel3D.StatisticalMechanics.Prism.Spin
import Mathlib.Tactic.Linarith

/-! One stationary Markov step on a finite cross section as a trial law
in ising-ii/lateral.md, lines 68–74. Its mean log density ratio uses
only the actual one- and two-row marginals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge

open Filter MeasureTheory
open scoped Topology

open Prism LayerChain

variable {N : ℕ+} (D : Stack N) (hβ : 0 ≤ D.β)

def meanLog (f : C(D.Row,ℝ)) : ℝ :=
  ∫ x, Real.log (f x) * D.marginal x ∂reference N D.B

def stepLog : C(D.Row × D.Row,ℝ) :=
  let A := spin N D.B hβ
  ⟨fun p => Real.log (A.T p.1 p.2) - Real.log (D.transition p),
    (A.continuous_link.log (fun p => (A.T_pos p.1 p.2).ne')).sub
      (D.transition.continuous.log (fun p => (D.transition_pos p).ne'))⟩

def increment : ℝ :=
  ∫ σ, stepLog D hβ (D.row 0 σ,D.row 1 σ) ∂D.μ.toMeasure

theorem integral_stepLog (n : ℕ) :
    (∫ σ, stepLog D hβ (D.row n σ,D.row (n+1) σ) ∂D.μ.toMeasure) = increment D hβ := by
  rw [D.integral_rows,increment,D.integral_rows 0]

theorem integral_row_log (n : ℕ) {f : C(D.Row,ℝ)} (hf : ∀ x, 0 < f x) :
    (∫ σ, Real.log (f (D.row n σ)) ∂D.μ.toMeasure) = meanLog D f :=
  D.integral_row n ⟨_,f.continuous.log fun x => (hf x).ne'⟩

theorem integral_advance (H : C(D.Row × D.Row,ℝ)) :
    (∫ x, D.advance H x * D.marginal x ∂reference N D.B) =
      ∫ σ, H (D.row 0 σ,D.row 1 σ) ∂D.μ.toMeasure := by
  rw [D.integral_rows 0]
  simp_rw [D.advance_mul]

theorem meanLog_nonneg : 0 ≤ meanLog D D.marginal := by
  have hi := integral_windowDensity_one (resamplesWindow_of_gibbs D.gibbs D.B)
  have hm := D.marginal.continuous
  have h := integral_mono (μ := reference N D.B)
    ((hm.sub (continuous_const (y := (1:ℝ)))).integrable_of_hasCompactSupport (.of_compactSpace _))
    (((hm.log (fun x => (D.marginal_pos x).ne')).mul hm).integrable_of_hasCompactSupport
      (.of_compactSpace _))
    (fun x => by
      have hx := Real.log_le_sub_one_of_pos (inv_pos.mpr (D.marginal_pos x))
      rw [Real.log_inv] at hx
      have hx' := mul_le_mul_of_nonneg_right hx (D.marginal_pos x).le
      rw [sub_mul,inv_mul_cancel₀ (D.marginal_pos x).ne'] at hx'
      change D.marginal x - 1 ≤ Real.log (D.marginal x) * D.marginal x
      linarith)
  simp only [Pi.sub_apply,Pi.mul_apply] at h
  rw [integral_sub (hm.integrable_of_hasCompactSupport (.of_compactSpace _)) (integrable_const _),
    integral_const,probReal_univ,one_smul,show (∫ x, D.marginal x ∂reference N D.B) = 1 from hi,
    sub_self] at h
  exact h

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge
end
