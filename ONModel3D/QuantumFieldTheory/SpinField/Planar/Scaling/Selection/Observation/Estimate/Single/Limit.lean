module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Single.Limit.Tail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Single.Iterate
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Replacement

/-! One coefficient controls every exterior prediction, with no
restriction on the ratio of the integer radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Single

open Stress.Fixed Stress.Fixed.Construction
open Equator.Window.Ramp.Budget.Plan.Scale
open Thermal.Exclusion.Wall.Prediction (Pin)
open Recovery.Layer.Match (Colors)

def Uniform (ν : State) (α N : ℝ) : Prop :=
  ∀ l : ℕ, 1 ≤ l → ∀ L : ℝ, 0 ≤ L → ∀ X : Fin 2 → Observable,
    Colors X → (∀ i, IsBoundedObservable (X i)) →
      (∀ i, DependsOn (X i) (box l : Set Site)) → (∀ i, prediction (X i) l ≤ L) →
        ∃ c, ∀ R : ℕ, l ≤ R → Fit ν α X l R c (N*L)

variable {ν : State} {α C H W B U N b c : ℝ} {l R : ℕ} {X : Fin 2 → Observable}

theorem Fit.change (a : Growth ν α C) (hl : 1 ≤ l) (hr : l ≤ R)
    (hf : ∀ i, IsBoundedObservable (X i)) (h : Fit ν α X l R b W)
    (hB : 0 < B) (hu : ∀ i, prediction (spin i) R ≤ B * leg ν R)
    (hU : 0 < U) (hc : |c| * leg ν l ≤ W)
    (hd : |b-c| * leg ν l ≤ U * W * gain α l R) :
    Fit ν α X l R c ((1+U*B)*W) := by
  have hl' := leg_pos a.free l
  have hr' := leg_pos a.free R
  have hw := (mul_nonneg (abs_nonneg _) hl'.le).trans hc
  refine ⟨hc.trans (le_mul_of_one_le_left hw (le_add_of_nonneg_right (by positivity))),?_⟩
  intro i
  have hi : IsBoundedObservable (spin i) := coordinate_bounded 0 i
  have he := sub_le_iff_le_add'.mp (abs_le.mp (prediction_substitution (hf i).1 hi b c R)).2
  refine he.trans ((add_le_add (h.2 i) (mul_le_mul ((le_div_iff₀ hl').mpr hd)
    (hu i) (prediction_nonneg _ _) (div_nonneg (mul_nonneg (mul_nonneg hU.le hw)
      (gain_pos α hl (hl.trans hr)).le) hl'.le))).trans_eq ?_)
  unfold price
  ring

theorem uniform (a : Growth ν α C) (hH : 0 < H) (hp : Pin H)
    (hN : 0 < N) (hu : LocalBound ν α N) :
    ∃ M : ℝ, 0 < M ∧ Uniform ν α M := by
  obtain ⟨B,hB,hb⟩ := center_upper a hH hp
  have ht := total_pos a.pos a.constant_pos hH
  refine ⟨(1+total α C H*B)*N,by positivity,fun l hl L hL X hx hf hs hw => ?_⟩
  obtain ⟨c,hc,hv⟩ := coefficient_limit a hH hp hl (hf 0) (hs 0)
    (fun R hR => hu l R hl hR L hL X hx hf hs hw)
  refine ⟨c,fun R hR => ?_⟩
  obtain ⟨b,he,hd⟩ := hv R hR
  rw [mul_assoc]
  exact he.change a hl hR hf hB (spin_upper hb (hl.trans hR)) ht hc hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Single
end
