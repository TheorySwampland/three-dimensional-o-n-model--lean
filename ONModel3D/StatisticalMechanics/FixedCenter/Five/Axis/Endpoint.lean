module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Axis.Subdivision
import Mathlib.MeasureTheory.Integral.Prod

/-! Integrating each circle layer at either endpoint gives the two factors
of the ordinary split weight. Both endpoints have the same normalizer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Axis

open MeasureTheory LeeYang PhaseDiagram Real
open LayerBridge.Capacity (exchange)
open Moderate.Coupling (tableSum)
open Split (x base four)
open scoped unitInterval

namespace Model

variable {V E : Type} [Fintype V] [Fintype E] (G : Model V E)

theorem integral_exchange (q : V → I) :
    (∫ z, exp (exchange G.u G.v G.bond (fill q z)) ∂XY.product (V ⊕ V)) =
      base G.u G.v G.J G.d (x G.d q) := by
  let e := MeasurableEquiv.sumPiEquivProdPi (fun _ : V ⊕ V => Circle)
  have hp : MeasurePreserving e.symm ((XY.product V).prod (XY.product V)) (XY.product (V ⊕ V)) :=
    measurePreserving_sumPiEquivProdPi_symm (fun _ : V ⊕ V => XY.uniform)
  have h1 (p : (V → Circle) × (V → Circle)) : (e.symm p) ∘ Sum.inl = p.1 :=
    congrArg Prod.fst (e.apply_symm_apply p)
  have h2 (p : (V → Circle) × (V → Circle)) : (e.symm p) ∘ Sum.inr = p.2 :=
    congrArg Prod.snd (e.apply_symm_apply p)
  rw [← hp.integral_comp']
  simp only [G.exchange_fill, h1, h2, exp_add, G.exp_layer]
  rw [integral_prod_mul]
  rfl

theorem mean_reading {F : (V → Spin 4) → ℝ} (hF : Continuous F) (t : ℝ)
    (T R : (V → I) → ℝ)
    (ht : ∀ q z, G.action t (fill q z) = exchange G.u G.v G.bond (fill q z) + T q)
    (hr : ∀ q z, F (fill q z) = R q) :
    mean (G.action t) F = (∫ q, base G.u G.v G.J G.d (x G.d q) * exp (T q) * R q) /
      LeeYang.partition (G.action 0) := by
  rw [mean, G.partition_eq, integral_fill (F := fun η => F η * exp (G.action t η))
    (hF.mul (G.continuous_action t).rexp)]
  refine congrArg (· / LeeYang.partition (G.action 0)) ?_
  refine integral_congr_ae (.of_forall fun q => ?_)
  simp only [ht, hr, exp_add, integral_const_mul, integral_mul_const, G.integral_exchange]
  ring

theorem mean_start {f : (V → ℝ) → ℝ} (hf : Continuous f) :
    mean (G.action 0) (fun η => f (left G.d η)) =
      (∫ q, base G.u G.v G.J G.d (x G.d q) * exp (G.s * ∑ i, x G.d q i) * f (x G.d q)) /
        LeeYang.partition (G.action 0) := by
  exact G.mean_reading (hf.comp (continuous_left _)) _ _ _
    (fun q z => by rw [G.action_zero, left_fill])
    (fun q z => by simp only [Function.comp_apply, left_fill])

theorem mean_end {g : (V → ℝ) → ℝ} (hg : Continuous g) :
    mean (G.action (π/2)) (fun η => g (left G.d η)) =
      (∫ q, base G.u G.v G.J G.d (x G.d q) * exp (G.s * ∑ i, (G.d - x G.d q) i) * g (x G.d q)) /
        LeeYang.partition (G.action 0) := by
  exact G.mean_reading (hg.comp (continuous_left _)) _ _ _
    (fun q z => by rw [G.action_end, right_fill])
    (fun q z => by simp only [Function.comp_apply, left_fill])

theorem mean_radial :
    mean (G.action 0) (radial G.d) =
      (∫ q, base G.u G.v G.J G.d (x G.d q) * exp (G.s * ∑ i, x G.d q i) *
        ∑ i, four (x G.d q i) ((G.d - x G.d q) i)) / LeeYang.partition (G.action 0) := by
  exact G.mean_reading (continuous_radial _) _ _ _
    (fun q z => by rw [G.action_zero, left_fill])
    (fun q z => by simp only [radial, left_fill, right_fill])

end Model

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Axis
end
