module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Localized.Extract
import Mathlib.Tactic.Positivity

/-! The normalized analytic residual vanishes on arbitrary finite moving inputs, including a pair of color measures. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized

open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open MvPowerSeries Module Finset Filter
open Magnetic.Germ (formal specialize)
open Power (shift evaluate_shift)
open scoped Topology Classical

variable {n M : ℕ} {X Y ι : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

open Network.Flow.Slot (Line extract)

theorem evaluate_zero {A : ℕ → Values n (X →L[ℝ] Y)} (ha : Tendsto A atTop (𝓝 0))
    (v : Values n X) : Tendsto (fun j => apply (A j) v) atTop (𝓝 0) := by
  refine tendsto_pi_nhds.mpr fun k => ?_
  have h (i j : Index n) : Tendsto (fun d => component k (basis n i * basis n j) •
      A d i (v j)) atTop (𝓝 0) := by
    have ht : Tendsto (fun d => A d i) atTop (𝓝 0) := tendsto_pi_nhds.mp ha i
    simpa using ((ContinuousLinearMap.apply ℝ Y (v j)).continuous.tendsto 0 |>.comp ht).const_smul
      (component k (basis n i * basis n j))
  simpa only [apply_at,sum_const_zero,Pi.zero_apply] using
    tendsto_finsetSum univ (fun i _ => tendsto_finsetSum univ fun j _ => h i j)

theorem action_projection (A : Values n (Y →L[ℝ] Y)) (P : X →L[ℝ] Y) (v : Values n X) :
    apply (fun i => (A i).comp P) v = apply A (fun i => P (v i)) := by
  funext i
  rw [apply_at,apply_at]
  rfl

variable [Fintype ι] [DecidableEq ι]
    {F : ι → MvPowerSeries ι ℝ} (hn : n ≤ M)
    (ψ : QuotientRing ι F M →ₐ[ℝ] RealJet n)

variable [CompleteSpace Y]
    {γ t : ℝ} {a : Jet ℂ n} {K : (ι → ℝ) → Line Y →L[ℝ] Line Y}

theorem residual_zero (ha : Jet.constant ℂ n a = (t:ℂ)) (ht : 0 < t) (hg : t < γ)
    (hK : AnalyticAt ℝ K 0) (P : X →L[ℝ] Y) (v : Values n X) :
    Tendsto (fun j : ℕ => shift (a^j)
      (apply (expand hn ψ (fun z => (extract γ j (K z)).comp P)) v)) atTop (𝓝 0) := by
  refine (evaluate_zero (contour_zero ha ht hg (expand hn ψ K)) (fun i => P (v i))).congr
    fun j => ?_
  let U : (Y →L[ℝ] Y) →L[ℝ] X →L[ℝ] Y := (ContinuousLinearMap.compL ℝ X Y Y).flip P
  let T := U.comp (extract γ j)
  change _ = shift (a^j) (apply (expand hn ψ (T ∘ K)) v)
  rw [expand_map hn ψ hK T]
  rw [show (fun i => T (expand hn ψ K i)) =
      (fun i => (extract γ j (expand hn ψ K i)).comp P) from rfl,
    action_projection,shift_left]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized
end
