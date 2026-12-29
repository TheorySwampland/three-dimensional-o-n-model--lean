module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Flow.Order
import Mathlib.Tactic.Linarith

/-! Balance the two residual covariances before integrating the
first precision. This preserves the two posterior square sums. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Flow

open MeasureTheory StatisticalMechanics StatisticalMechanics.FixedCenter.Five
open StatisticalMechanics.LayerBridge.Capacity (splice)
open StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment (Bounded)
open NonGaussian.Bridge.Prediction (coord coord_cont)
open Stress.Fixed.Construction.Posterior.Precision
open Scaling.Equator.Window.Bridge (Channel)
open Scaling.Equator.Window.Bridge.Channel (Data extend)

variable {I E K L : Type} [Fintype I] [Fintype E] [DecidableEq I] [Fintype K] [Fintype L]
    (A : Channel I K) (B : Channel I L) (g : NonGaussian.Bridge.Graph I E) (S : Finset I)

local notation "SpinSpace" => (I → Spin 2)

variable {F G : (I → Spin 2) → ℝ} {w : Data I K → ℝ} {T : ℝ}

theorem earlier (hw : Bounded w) :
    (∫ p, w (before p) ∂((A.join B).joint g S).toMeasure) =
      ∫ p, w p ∂(A.joint g S).toMeasure := by
  rw [← predict_integral A B g S (hw.comp (measurable_before (L := L)))]
  refine integral_congr_ae (.of_forall fun p => ?_)
  change (∫ _q, w p ∂(A.family g S p).toMeasure.prod (Heat.noise L)) = w p
  rw [integral_const,probReal_univ,one_smul]

private theorem weighted (hT : 0 < T) (x y : ℝ) :
    |x*y| ≤ T * x^2 + y^2/T := by
  rw [abs_mul,← sub_le_iff_le_add',le_div_iff₀ hT]
  nlinarith only [sq_nonneg (T*|x|-|y|),sq_nonneg (T*x),sq_nonneg y,sq_abs y,
    congrArg (fun r : ℝ => T^2*r) (sq_abs x)]

theorem balance (hT : 0 < T) (hw : Bounded w) (hf : Continuous F) (hg : Continuous G) :
    amount (A.join B) g S (w ∘ before) F G ≤
      T * (∫ p, w p ^ 2 ∂(A.joint g S).toMeasure) + pairedSquare (A.join B) g S F G / T := by
  let P := ((A.join B).joint g S).toMeasure
  have hl := hw.comp (measurable_before (L := L))
  have hr := connected_bounded (A.join B) g S hf hg
  have ha := ((hl.pow 2).integrable P).const_mul T
  have hb := ((hr.pow 2).integrable P).div_const T
  refine (integral_mono ((hl.mul hr).abs.integrable P) (ha.add hb)
    (fun p => weighted hT _ _)).trans_eq ?_
  erw [integral_add ha hb,integral_const_mul,integral_div]
  exact congrArg (fun z => T * z + pairedSquare (A.join B) g S F G / T)
    (earlier A B g S (hw.pow 2))

variable {J : Type} [Fintype J] (D : Channel I J) {H : ℝ}

theorem one (hf : Continuous F) (hg : Continuous G) (hT : 0 < T) (t : ℝ) (i : K)
    (h : let P := D.join (A.scale (Real.sqrt t))
      ∀ u ∈ Set.Icc (0:ℝ) 1, (∑ j, (B.amp j)^2 *
        charge P B g S (connected P g S (root A i) F) (root A i) G u j) ≤ H) :
    let P := D.join (A.scale (Real.sqrt t))
    let Q := (D.join B).join (A.scale (Real.sqrt t))
    (∫ p, connected P g S (root A i) F p *
      connected P g S (root A i) G p ∂(P.joint g S).toMeasure) ≤
      T * pairedSquare P g S (root A i) F + pairedSquare Q g S (root A i) G / T + H := by
  let P := D.join (A.scale (Real.sqrt t))
  have hr := root_cont A i
  have hw := connected_bounded P g S hr hf
  have hs := payment P B g S hw hr hg h
  have hb := balance P B g S hT hw hr hg
  rw [reverse (A.scale (Real.sqrt t)) B g S D] at hb
  exact le_trans ((le_abs_self _).trans abs_integral_le_integral_abs)
    (hs.trans (add_le_add hb le_rfl))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Flow
end
