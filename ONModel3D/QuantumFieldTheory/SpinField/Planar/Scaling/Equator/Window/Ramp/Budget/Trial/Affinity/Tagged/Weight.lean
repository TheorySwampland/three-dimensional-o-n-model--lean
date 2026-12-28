module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Tagged.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Strip
import Mathlib.Tactic.Ring

/-! Removing the two internal weights from the joint density and
from the product of its marginals leaves the same nonnegative factor.
This remains true after rotating the second table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Tagged

open StatisticalMechanics LayerBridge.Twist
open Stress.Fixed.Gap.Arm.Uncolored

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {S T I O : Finset V} {x y : E → V} {J : E → ℝ} {f g : V → V} {i j : V}
    {U R : (V → Circle) → ℝ} {F : (V → Circle) → (V → Circle) → ℝ}

def weight (S T : Finset V) (x y : E → V) (J : E → ℝ) (U R : (V → Circle) → ℝ)
    (F : (V → Circle) → (V → Circle) → ℝ) (a b : V → Circle) :=
  U a * graphWeight x y (inside S x y J) a *
    (R b * graphWeight x y (inside T x y J) b) * F a b

def together (S T : Finset V) (W U R : (V → Circle) → ℝ)
    (F : (V → Circle) → (V → Circle) → ℝ) (z : Circle) (p : (V → Circle) × (V → Circle)) :=
  U p.1 * R p.2 * F p.1 p.2 * Affinity.even S T W p.1 (spin z p.2)

def apart (S T : Finset V) (W U R : (V → Circle) → ℝ)
    (F : (V → Circle) → (V → Circle) → ℝ) (p : (V → Circle) × (V → Circle)) :=
  U p.1 * R p.2 * F p.1 p.2 * (pinned S W p.1 * pinned T W p.2)

omit [Fintype V] in
theorem invariant (hU : IsRecord S I x y J f U) (hR : IsRecord T O x y J g R)
    (h₁ : ∀ a b (r : V → Bool), r i = true → F (flip f r a) b = F a b)
    (h₂ : ∀ a b (r : V → Bool), r j = true → F a (flip g r b) = F a b)
    (a b : V → Circle) {r s : V → Bool} (hr : r i = true) (hs : s j = true) :
    weight S T x y J U R F (flip f r a) (flip g s b) = weight S T x y J U R F a b := by
  rw [weight,weight,hU.invariant,hR.invariant,h₁ _ _ _ hr,h₂ _ _ _ hs]

theorem together_eq (hd : Disjoint S T) (h : Separate S T x y J) (a b : V → Circle) (z : Circle) :
    together S T (graphWeight x y J) U R F z (a,b) =
      weight S T x y J U R F a b *
        Affinity.even S T (graphWeight x y (outside (S ∪ T) x y J)) a (spin z b) := by
  rw [together, even_both hd h,weight_spin,weight]
  ring

theorem apart_eq (a b : V → Circle) :
    apart S T (graphWeight x y J) U R F (a,b) =
      weight S T x y J U R F a b *
        (pinned S (graphWeight x y (outside S x y J)) a *
         pinned T (graphWeight x y (outside T x y J)) b) := by
  rw [apart, pinned_split S x y J, pinned_split T x y J, weight]
  ring

variable {W : (V → Circle) → ℝ}

theorem continuous_together (S T : Finset V) (hW : Continuous W)
    (hU : Continuous U) (hR : Continuous R) (hF : Continuous F.uncurry) (z : Circle) :
    Continuous (together S T W U R F z) := by
  have hs : Continuous (spin z : (V → Circle) → (V → Circle)) :=
    continuous_pi fun i => continuous_const.mul (continuous_apply i)
  have hj : Continuous (fun p : (V → Circle) × (V → Circle) => joint S T W p.1 p.2) :=
    (continuous_pinned _ hW).comp (continuous_fixAngles S)
  have ha : Continuous (fun p : (V → Circle) × (V → Circle) => spin z p.2) := hs.comp continuous_snd
  have hb := ((hj.comp (continuous_fst.prodMk ha)).add
    (hj.comp (continuous_fst.prodMk ha.neg))).div_const 2
  exact (((hU.comp continuous_fst).mul (hR.comp continuous_snd)).mul hF).mul hb

theorem continuous_apart (S T : Finset V) (hW : Continuous W)
    (hU : Continuous U) (hR : Continuous R) (hF : Continuous F.uncurry) :
    Continuous (apart S T W U R F) :=
  (((hU.comp continuous_fst).mul (hR.comp continuous_snd)).mul hF).mul
    (((continuous_pinned S hW).comp continuous_fst).mul
      ((continuous_pinned T hW).comp continuous_snd))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Tagged
end
