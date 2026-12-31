module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Sum the sources after predicting separately to the same terminal time.
No moment estimate is iterated on a previously predicted input. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth

open Filter Finset MeasureTheory Reference Carrier
open Meet.Reading (Hilbert)
open Meet.Terminal (rule)
open UniqueCFT.Report (Law)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (extent width_extent)
open History (Stage)
open Carrier.Balance (Book)
open Joining.Projection (Bounds Adjoint)
open Recovery.Letter.Restart.Symmetry (Group3)
open Tier (Slim Respects)
open Real (exp)
open scoped Classical Topology

variable {A U : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {m i j k L₀ : ℕ} {a : Bounds} {K : Channel (width m) A}
    {r : Tier.Route A (Word A m)} {J : Word A m → Law U} {b : U → A} {G : Book (Word A m) U}
    {s : List (Stage (Word A m × U))} {t : Carrier.Balance.Track A r J b G}
    {β : Group3 →* Equiv.Perm A} {d D c C : ℝ}
    (x : Passage.Process β a t s)

open Joining.Projection (endRate endCost)
variable {x}

/-- After summing through time i, retain enough of the budget for all later inputs. -/
private theorem reserve (hm : 1 ≤ m) (h : i < j) {E : ℝ} (hE : 0 ≤ E) :
    (2*E*(width m:ℝ)^(3*j) - E*(width m:ℝ)^(3*(j-i))) +
      E*(width m:ℝ)^(3*(j-(i+1))) ≤
        2*E*(width m:ℝ)^(3*j) - E*(width m:ℝ)^(3*(j-(i+1))) := by
  have hw : 2 ≤ (width m:ℝ)^3 := by
    have hw' : (2:ℝ) ≤ width m := by exact_mod_cast (show 2 ≤ width m by unfold width; omega)
    exact le_trans (by norm_num : (2:ℝ) ≤ 2^3) (pow_le_pow_left₀ (by norm_num) hw' 3)
  have he := mul_le_mul_of_nonneg_left hw
    (show 0 ≤ E*(width m:ℝ)^(3*(j-(i+1))) by positivity)
  rw [show 3*(j-i) = 3*(j-(i+1))+3 by omega,pow_add]
  linarith only [he]

theorem series (hm : 1 ≤ m) (hs : Shielded x c C) (hc : 0 < c) (hC : 0 ≤ C)
    (hk : 2 ≤ k) (hd : 0 < d)
    (Y : ∀ i, Hilbert (x.law i)) (N : ∀ i, Hilbert (x.law (i+1)))
    (hy : ∀ i, Y (i+1) = x.step i (Y i) + N i)
    (hv : Slim (x.strict 0) (2*k) d D (Y 0))
    (hn : ∀ i, Slim (x.strict (i+1)) (2*k) d D (N i)) (j : ℕ) :
    Slim (x.strict j) k (min d (endRate k c d))
      (2*max D (endCost k c C d D)*(width m:ℝ)^(3*j)) (Y j) := by
  let E := max D (endCost k c C d D)
  have hE : 0 ≤ E := hv.nonneg.trans (le_max_left _ _)
  have hpartial (i : ℕ) (hi : i ≤ j) :
      Slim (x.strict j) k (min d (endRate k c d))
        (2*E*(width m:ℝ)^(3*j)-E*(width m:ℝ)^(3*(j-i))) (forward x i j (Y i)) := by
    induction i with
    | zero =>
      refine (forward_slim hs hc hC hk hd hv hi).mono le_rfl (le_of_eq ?_)
      rw [Nat.sub_zero]
      dsimp [E]
      ring
    | succ i ih =>
      rw [hy,map_add,forward_first x hi]
      exact ((ih (by omega)).add (by omega : 1 ≤ k)
        (forward_slim hs hc hC hk hd (hn i) hi)).mono le_rfl (reserve hm hi hE)
  have hf := hpartial j le_rfl
  rw [forward_self] at hf
  exact hf.mono le_rfl (sub_le_self _ (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth
end
