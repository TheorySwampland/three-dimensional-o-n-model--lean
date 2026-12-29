module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Spatial.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Spatial.Deletion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Spatial.Doubling

/-! # Doubling the exponential parameter across a full generation -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Spatial

open MeasureTheory Filter StatisticalMechanics PhaseDiagram
open Equator.Window
open Equator.Window.Ramp.Budget.Trial.Spatial (Reading Scale normalized integrable
  Color center Group batch budget group_card colors)
open scoped Topology

variable {b : Length.Band} {r m n p : ℕ} {o x y : Site} {s : ℕ → ℝ} {β C : ℝ}
variable {F : Reading} {k : ℕ} {t L : ℝ}

def Bound (b : Length.Band) (s : ℕ → ℝ) (r : ℕ) (F : Reading) (n : ℕ) (t : ℝ) : Prop :=
  ∀ o, (∫ σ, Real.exp (t * normalized s r F n o σ) ∂(reference b n o).toMeasure) ≤ 2

namespace Control

variable (h : Control b s C r F)

include h

theorem batch_bound (hr : 1 ≤ r) (hm : 2*r ≤ m) (hn : 3*m ≤ n)
    (hk : n < (m+1)*k) (hL : 0 < L) (hd : CostBound b L)
    (hb : Bound b s r F m t) (o : Site) (c : Color) :
    (∫ σ, Real.exp (batch s r F n m o t c σ) ∂(reference b n o).toMeasure) ≤ budget L k := by
  let G (i : Group n m c) (σ : SpinConfiguration 2) :=
    Real.exp (t * normalized s r F m (center o i.val) σ)
  have hc (i : Group n m c) : Continuous (G i) :=
    (continuous_const.mul (h.continuous_normalized hm _)).rexp
  have hl (i : Group n m c) :
      DependsOn (G i) (move (center o i.val) (box (32*m)) : Set Site) := by
    have ht := (h.local_total hm (center o i.val)).mono (Finset.coe_subset.mpr
      (show move (center o i.val) (box (2*m+1)) ⊆ move (center o i.val) (box (32*m)) from
        Prediction.move_inside (by rw [Prediction.gap_self]; omega)))
    exact fun _ _ he => by simp only [G,normalized,ht he]
  have he (σ) : Real.exp (batch s r F n m o t c σ) = ∏ i, G i σ :=
    Real.exp_sum _ _
  simp_rw [he]
  refine (product (by omega : 1 ≤ m) hn hL hd o c G hc
    (fun _ _ => (Real.exp_pos _).le) hl).trans ?_
  have hu : (∏ i, ∫ σ, G i σ ∂(reference b m (center o i.val)).toMeasure) ≤
      (2:ℝ) ^ Fintype.card (Group n m c) := by
    refine (Finset.prod_le_prod₀ (fun _ _ => integral_nonneg fun _ => (Real.exp_pos _).le)
      (fun i _ => hb (center o i.val))).trans_eq ?_
    rw [Finset.prod_const,Finset.card_univ]
  refine (mul_le_mul_of_nonneg_left hu (pow_pos hL _).le).trans ?_
  rw [← mul_pow,mul_comm L]
  exact (pow_le_pow_left₀ (by positivity) (le_max_right _ _) _).trans
    (pow_le_pow_right₀ (le_max_left _ _) (group_card (by omega) hk c))

theorem doubled (hs : Scale s β C) (hr : 1 ≤ r) (hm : 2*r ≤ m) (hn : 3*m ≤ n)
    (hk : n < (m+1)*k) (hg : 2 * colors * Equator.Window.Ramp.Budget.Trial.Spatial.weight s r n ≤
      Equator.Window.Ramp.Budget.Trial.Spatial.weight s r m)
    (hL : 0 < L) (hd : CostBound b L) (ht : 0 < t) (hb : Bound b s r F m t) (o : Site) :
    (∫ σ, Real.exp (2*t * normalized s r F n o σ) ∂(reference b n o).toMeasure) ≤ budget L k :=
  jensen (updates (by omega : 1 ≤ n) o)
    (continuous_const.mul (h.continuous_normalized (by omega : 2*r ≤ n) o))
    (h.continuous_batch hm n o t) (h.step hs hr hm hn hg ht o)
    (h.batch_bound hr hm hn hk hL hd hb o)

end Control

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Spatial
end
