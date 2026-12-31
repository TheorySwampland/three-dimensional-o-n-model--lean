module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Fast.Recurrence
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Choose the initial estimate after the size of the counterterm
has been fixed. This choice works for every support and cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed

open Finset
open Acceleration.Start (Operation Recipe)

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {l k m n : ℕ} {D : Operation G}


open Real Filter
open scoped Classical Topology

variable {I A : Type} [Fintype A] {X : Finset I} {a C t K : ℝ}
    {R : Recipe V G H} {P : (↥X → A) → Inputs V G} {cut : ℕ → Submodule ℝ G}

def budget (A : Type) [Fintype A] (C K : ℝ) :=
  2 * Fintype.card A * (factor C * max 1 K)

def Small (A : Type) [Fintype A] (C K a t : ℝ) : Prop :=
  factor C * (max 1 K * ‖t‖) ≤ 1/2 ∧
    Fintype.card A * (factor C * (max 1 K * ‖t‖)) * exp a ≤ 1

theorem budget_nonneg (A : Type) [Fintype A] (hC : 1 ≤ C) (K : ℝ) : 0 ≤ budget A C K := by
  have := factor_nonneg hC
  have : 0 ≤ max 1 K := zero_le_one.trans (le_max_left _ _)
  unfold budget
  positivity

theorem small (A : Type) [Fintype A] (C K a : ℝ) :
    ∀ᶠ t in 𝓝 (0:ℝ), Small A C K a t := by
  have h : Tendsto (fun t : ℝ => factor C * (max 1 K * ‖t‖)) (𝓝 0) (𝓝 0) := by
    simpa only [norm_zero,mul_zero] using
      (((continuous_norm.tendsto (0:ℝ)).const_mul (max 1 K)).const_mul (factor C))
  have h' : Tendsto (fun t : ℝ => Fintype.card A *
      (factor C * (max 1 K * ‖t‖)) * exp a) (𝓝 0) (𝓝 0) := by
    simpa only [mul_zero,zero_mul] using ((h.const_mul (Fintype.card A:ℝ)).mul_const (exp a))
  exact (h.eventually_le_const (by norm_num : (0:ℝ) < 1/2)).and (h'.eventually_le_const zero_lt_one)

theorem Small.initial (hs : Small A C K a t) {v : V} (hv : ‖v‖ ≤ K*‖t‖)
    (hx : X.Nonempty) (hr : ∀ i, Registered R (P i) X.card cut)
    (hc : ∀ i, Cost R (P i) X.card C) (hC : 1 ≤ C) :
    Activity.size (fun i => value R (P i) (t,v)) * exp (a*(X.card-1:ℕ)) ≤
      budget A C K * ‖t‖ := by
  have hz : ‖(t,v)‖ ≤ max 1 K * ‖t‖ := by
    rw [Prod.norm_def,max_mul_of_nonneg _ _ (norm_nonneg _),one_mul]
    exact max_le_max le_rfl hv
  have hf := mul_le_mul_of_nonneg_left hz (factor_nonneg hC)
  have hd := mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg (Fintype.card A))
  refine (weighted hx hr hc hC (hf.trans hs.1)
    ((mul_le_mul_of_nonneg_right hd (exp_pos a).le).trans hs.2)).trans ?_
  unfold budget
  rw [mul_assoc ((2:ℝ)*↑(Fintype.card A)),mul_assoc (factor C)]
  exact mul_le_mul_of_nonneg_left hf (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
