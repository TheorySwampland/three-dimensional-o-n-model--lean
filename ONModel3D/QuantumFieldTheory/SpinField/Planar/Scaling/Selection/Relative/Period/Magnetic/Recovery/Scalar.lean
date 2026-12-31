module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Closed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Power.Constant

/-! Elementary operations on jet representatives and moving probes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery

open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open MvPowerSeries Finset Filter
open Power (evaluate_add evaluate_pure)
open Magnetic.Germ (formal specialize)
open scoped Topology

variable {ι X I : Type} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : ι → MvPowerSeries ι ℝ} {n M : ℕ} (hn : n ≤ M)
    (ψ : QuotientRing ι F M →ₐ[ℝ] RealJet n) {x y : (ι → ℝ) → X}

theorem pair_pure (a : Values n (X →L[ℝ] ℝ)) (t : Jet ℂ n) (x : X) :
    pair a (Power.pure t x) = evaluate a (ContinuousLinearMap.apply ℝ ℝ x) * t := by
  unfold pair
  simp_rw [evaluate_pure]
  simp only [evaluate,sum_mul,mul_smul_comm,smul_mul_assoc,ContinuousLinearMap.apply_apply]

theorem pair_add (a : Values n (X →L[ℝ] ℝ)) (v w : Values n X) :
    pair a (v+w) = pair a v + pair a w := by
  simp only [pair,evaluate_add,mul_add,sum_add_distrib]

theorem pair_sub (a : Values n (X →L[ℝ] ℝ)) (v w : Values n X) :
    pair a (v-w) = pair a v - pair a w := by
  simp only [pair,evaluate,Pi.sub_apply,map_sub,sub_smul,sum_sub_distrib,mul_sub]

variable [CompleteSpace X]

theorem expand_const (a : X) :
    expand hn ψ (fun _ => a) = Power.pure 1 a := by
  refine expand_ext fun f => ?_
  rw [evaluate_expand hn ψ analyticAt_const,evaluate_pure]
  exact (mul_one _).symm.trans (constant ψ (f a) 1)

theorem expand_add (hx : AnalyticAt ℝ x 0) (hy : AnalyticAt ℝ y 0) :
    expand hn ψ (fun z => x z + y z) = expand hn ψ x + expand hn ψ y := by
  refine expand_ext fun f => ?_
  rw [evaluate_expand hn ψ (show AnalyticAt ℝ (fun z => x z + y z) 0 from hx.add hy),evaluate_add,evaluate_expand hn ψ hx,
    evaluate_expand hn ψ hy]
  change specialize ψ (formal (fun z => f (x z + y z))) = _
  simp_rw [map_add]
  have ha : AnalyticAt ℝ (fun z => f (x z)) 0 := (f.analyticAt _).comp hx
  have hb : AnalyticAt ℝ (fun z => f (y z)) 0 := (f.analyticAt _).comp hy
  rw [Magnetic.Germ.formal_add ha hb,map_add]
  rfl

include hn in
theorem pair_ext {S : Submodule ℝ (X →L[ℝ] ℝ)} (hs : IsClosed (S : Set (X →L[ℝ] ℝ)))
    (p : I → X) (hc : ∀ a ∈ S, (∀ i, a (p i) = 0) → a = 0)
    {a b : (ι → ℝ) → X →L[ℝ] ℝ} (ha : AnalyticAt ℝ a 0) (hb : AnalyticAt ℝ b 0)
    (he : ∀ᶠ z in 𝓝 0, a z ∈ S) (hg : ∀ᶠ z in 𝓝 0, b z ∈ S)
    (ht : ∀ i, specialize ψ (formal (fun z => a z (p i))) =
      specialize ψ (formal (fun z => b z (p i)))) (hx : AnalyticAt ℝ x 0) :
    specialize ψ (formal (fun z => a z (x z))) =
      specialize ψ (formal (fun z => b z (x z))) := by
  rw [← pair_expand hn ψ ha hx,← pair_expand hn ψ hb hx,
    expand_eq hn ψ hs (fun i => ContinuousLinearMap.apply ℝ ℝ (p i)) hc ha hb he hg ht]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery
end
