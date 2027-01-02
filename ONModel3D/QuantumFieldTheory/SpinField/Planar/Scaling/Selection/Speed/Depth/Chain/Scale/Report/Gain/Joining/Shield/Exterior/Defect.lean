module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Exterior.Scope
import Mathlib.Tactic.Abel

/-! Keep the commutator in time order. The term at relative degree zero is the direct difference of the physical rows, even at a high Taylor order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior

open Finset Network Network.Flow
open Acceleration.Start (damp)
open Scaling.Selection.Letter.Period.Magnetic (N)
open scoped Classical

variable {κ W : Type} [MeasurableSpace W] {F : Frame κ}
    {B : ℝ} {η θ : Wide} {X : Finset Site} (D : Record F W η θ B X)
variable {V : Type} [MeasurableSpace V] {C : ℝ} {Y : Finset Site}
    (L : Record F V η θ C Y)
    (φ : W → V) (hφ : Measurable φ) (hG : ∀ w, L.graph (φ w) = D.graph w)

variable (hD : D.Natural) (hL : L.Natural)
local notation "R" => correction D L φ hφ hG hD hL

def defect (i j : ℕ) (f : space L) :=
  step D hD i (R j f) - R j (step L hL i f)

theorem recursion (n : ℕ) (f : space L) :
    ((n+1:ℕ):ℝ) • R (n+1) f = ∑ i ∈ range (n+1), defect D L φ hφ hG hD hL i (n-i) f := by
  rw [correction,change,LinearMap.smul_apply,
    smul_inv_smul₀ (Nat.cast_pos.mpr (Nat.succ_pos n)).ne']
  simp only [LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.sub_apply,defect,correction]

def readAt (a : Band η θ) (w : W) : space D →ₗ[ℝ] ℝ :=
  (Table.eval w).toLinearMap.comp (valueAt D a)

theorem defect_zero (i : ℕ) (f : space L) (a : Band η θ) (w : W) :
    readAt D a w (defect D L φ hφ hG hD hL i 0 f) =
      N.eval W (D.run a i w) (N.pre φ hφ (valueAt L a f)) -
      N.eval V (L.run a i (φ w)) (valueAt L a f) := by
  rw [defect,map_sub,correction,change]
  change valueAt D a (step D hD i (origin D L φ hφ hG f)) w -
    valueAt D a (origin D L φ hφ hG (step L hL i f)) w = _
  rw [step_at,origin_pre,origin_at,step_at]

theorem defect_recursion (n : ℕ) (f : space L) (a : Band η θ) (w : W)
    (d : ℝ) (hd : N.eval V (L.run a n (φ w)) (valueAt L a f) =
      N.eval W (D.run a n w) (N.pre φ hφ (valueAt L a f)) + d) :
    ((n+1:ℕ):ℝ) * valueAt D a (R (n+1) f) w + d =
      ∑ i ∈ range n, readAt D a w (defect D L φ hφ hG hD hL i (n-i) f) := by
  have hh := congrArg (readAt D a w) (recursion D L φ hφ hG hD hL n f)
  rw [map_smul,smul_eq_mul,map_sum,sum_range_succ,Nat.sub_self,defect_zero,hd] at hh
  exact (congrArg (· + d) hh).trans (by abel)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior
end
