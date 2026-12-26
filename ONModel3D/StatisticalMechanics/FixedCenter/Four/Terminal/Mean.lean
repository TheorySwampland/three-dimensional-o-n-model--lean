module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Terminal.Definition

/-! The exponential of the mean is at most the exponential moment.
Conservation also bounds the central count by the terminal count plus
the central coupling, without ordering the strengths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Terminal

open Finset MeasureTheory PhaseDiagram Four.Stream
open Leaf (Side)
open Five.Angular (Flow)
open scoped Classical

variable {N : ℕ+} {V E : Type} {m : ℕ} {s Δ B : ℝ}

theorem tangent (x y : ℝ) : (x + (1-y))*Real.exp y ≤ Real.exp x := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (x-y)) (Real.exp_pos y).le
  rwa [← Real.exp_add, sub_add_cancel, show x-y+1 = x + (1-y) by ring] at h

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

theorem exp_mean (u v : E → V) {J : E → ℝ} (hJ : ∀ e, 0 ≤ J e) (t : E → ℝ) (e : E) :
    Real.exp (Arrow.mean u v J t e) ≤
      Five.Angular.Z u v (Arrow.scale J (Pi.single e 1) 1) t 1 / Five.Angular.Z u v J t 1 := by
  let M := Arrow.mean u v J t e
  have hm : HasSum (fun n => Arrow.law u v J t n * Arrow.total n e) M :=
    (Arrow.moment_total u v hJ t e).hasSum
  have hx := ((hm.add ((Arrow.hasSum_law u v hJ t).mul_right (1-M))).mul_right (Real.exp M))
  rw [one_mul, add_sub_cancel, one_mul] at hx
  have he := Arrow.hasSum_exp_load u v J t (Pi.single e 1) 1
  simp only [Arrow.load_single, one_mul] at he
  refine hasSum_le (fun n => ?_) hx he
  rw [← mul_add, mul_assoc]
  exact mul_le_mul_of_nonneg_left (tangent _ _) (Arrow.law_nonneg u v hJ t n)

omit [DecidableEq E] in
theorem mean_compare (u v : E → V) {J : E → ℝ} (hJ : ∀ e, 0 ≤ J e) (t : E → ℝ)
    {k c : E} (hk : Strand.Link u v k c) (hoff : ∀ e, u e ≠ v e) (hc : 0 < J c) :
    Arrow.mean u v J t c ≤ Arrow.mean u v J t k + J c := by
  rw [Net.mean_eq u v hJ t hc]
  have hs := (Arrow.moment_total u v hJ t k).hasSum.add
    ((Arrow.hasSum_law u v hJ t).mul_right (J c))
  rw [one_mul] at hs
  refine hasSum_le (fun n => ?_) (Net.moment_psi u v hJ t hc).hasSum hs
  by_cases hn : Five.Angular.atom u v J t n = 0
  · simp [Arrow.law_eq, hn]
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (Arrow.law_nonneg u v hJ t n)
  rw [← hk.abs_net hoff hn]
  exact (Bessel.psi_le_add hc _).trans (add_le_add (Net.order_le_total _ _) le_rfl)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Terminal
end
