module

public import ONModel3D.StatisticalMechanics.Susceptibility.Turn.Layer
public import ONModel3D.StatisticalMechanics.Susceptibility.Turn.Expansion
public import ONModel3D.StatisticalMechanics.Susceptibility.Torus.Frame
import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Torus

/-! Time reflection with fields which depend on the first spatial coordinate.
Each site receives the same share as a lateral edge leaving it. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Turn

open MeasureTheory LeeYang PhaseDiagram
open PhaseDiagram.Threshold (Side Cube project)
open FixedCenter.Large.Spectrum (Mirror)
open Susceptibility.Torus (frame)
open Stiffness.Slab (profile)

variable {N : ℕ+} {D : ℝ} {L : Side}
  (G : Torus.Data N D) (f : ZMod L.val → ℝ)
  {s t : ZMod L.val} {R : Mirror (project L) 2}

def localField (x : Cube L) (σ : Cube L → Spin N) : ℝ :=
  ∑ i, (G.w i + profile G.i (fun y : Cube L => f (y 0)) x i) * (σ x).val i

def halfField (R : Mirror (project L) 2) (σ : Cube L → Spin N) : ℝ :=
  ∑ x, R.share x 0 * localField G f x σ

theorem continuous_halfField (R : Mirror (project L) 2) :
    Continuous (halfField G f R) :=
  continuous_finsetSum _ fun x _ => continuous_const.mul
    (continuous_finsetSum _ fun i _ => continuous_const.mul
      (ExternalField.Decay.continuous_coord x i))

theorem dependsOn_halfField (R : Mirror (project L) 2) :
    DependsOn (halfField G f R) R.half := by
  intro σ η h
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : R.share x 0 = 0
  · rw [hx, zero_mul, zero_mul]
  · simp only [localField, h x (R.inside x 0 hx).1]

theorem field_split (h : Across s t R) (σ : Cube L → Spin N) :
    (∑ x, localField G f x σ) = halfField G f R σ + halfField G f R (σ ∘ R.map) := by
  have he : halfField G f R (σ ∘ R.map) =
      ∑ x, R.share (R.map x) 0 * localField G f x σ := by
    refine Fintype.sum_equiv R.equiv _ _ fun x => ?_
    simp only [FixedCenter.Large.Spectrum.Mirror.equiv_apply, R.involutive x, localField,
      Function.comp_apply, profile, h.first]
  rw [he, halfField, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← add_mul, R.lateral_share x 0 (by decide), one_mul]

theorem action_split (h : Across s t R) (σ : Cube L → Spin N) :
    (frame G L).action (fun x => f (x 0)) σ =
      G.β * torusEnergy (project L) σ + (halfField G f R σ + halfField G f R (σ ∘ R.map)) := by
  rw [← field_split G f h σ]
  simp only [Frame.action, frame, ExternalField.Decay.graphAction,
    ← FixedCenter.Large.Plane.action_eq, FixedCenter.Large.action, localField,
    Pi.add_apply, Pi.zero_apply, zero_mul, sub_zero]

/-- Reflection positivity for this field, with no sign condition on the
site coupling. -/
theorem mean_reflect_nonneg (h : Across s t R) {F : (Cube L → Spin N) → ℝ}
    (hc : Continuous F) (hd : DependsOn F R.half) :
    0 ≤ mean ((frame G L).action (fun x => f (x 0))) (fun σ => F σ * F (σ ∘ R.map)) := by
  let B (σ : Cube L → Spin N) := F σ * Real.exp (halfField G f R σ)
  have hB : Continuous B := hc.mul (continuous_halfField G f R).rexp
  have hdB : DependsOn B R.half := fun σ η he => by
    simp only [B, hd he, dependsOn_halfField G f R he]
  have hm := R.integral_nonneg G.pos.le hB hdB
  rw [integral_torusLaw, le_div_iff₀ (torusPartition_pos _ _ _), zero_mul] at hm
  rw [mean]
  refine div_nonneg (hm.trans_eq (integral_congr_ae (.of_forall fun σ => ?_)))
    (LeeYang.partition_pos (Probe.continuous_action _ _)).le
  simp only [B, torusWeight, action_split G f h, Real.exp_add]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Turn
end
