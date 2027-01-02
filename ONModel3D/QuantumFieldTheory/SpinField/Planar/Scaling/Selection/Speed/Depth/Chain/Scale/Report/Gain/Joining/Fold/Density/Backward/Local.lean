module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Backward.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Backward.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Bound
import Mathlib.Tactic.Ring

/-! Localize both terms of the exact reverse equation at one and the same radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Backward

open Finset Reference
open Actual
open Actual.Update.Power (Pair Form extract update update_form)
open Actual.Jet (curve point layers)
open Actual.Ancestor Advance Marginal.Field
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Reading (positive)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m s : ℕ} {K : Channel (width m) A} {p q : Letters A}
    (hc : Meet.Mixing.Interior K) (hp : ∀ S x, 0 < entries p S x)
    (hq : ∀ S x, 0 < entries q S x)

open WordJet PowerSeries
open Recovery.Layer.Band.Tree (combine le_combine)
open Recovery.Letter (Word)
open Potential.Posterior (projection projection_eq crop)
variable {κ : ℝ} {u : ℕ → Letters A} (hκ : 0 < κ)
    (hu : ∀ i, Lower (u i) κ) (Y : Jet.Field u) (F : Jet.Law A s)
    (V : Jet.Field u) (T : Jet.Law A s) (i : ℕ)

local notation "p₀" => positive (hu i) hκ
local notation "p₁" => positive (hu (i+1)) hκ
local notation "a" => point hκ hu Y F i
local notation "b" => point hκ hu V T i

open Real (exp)
open Actual.Ancestor.Advance (weighted cut_cost)
open Reverse (Cost)

variable {n M k r l : ℕ} {B D c ρ : ℝ}

set_option maxHeartbeats 1600000 in
theorem localize (ht : K.push (u i) = u (i+1))
    (he : ∀ n ≤ k, Interior.defect hc hκ hu (T n) (layers hκ hu V n) i =
      (Potential.source hc hκ hu Y F V T n i).2)
    (hr : 0 < r) (hB : 1 ≤ B) (hD : 0 < D) (hc' : 0 < c) (hρ : 2*c ≤ ρ)
    (hf : ∀ j ≤ k, Cost (u (i+1)) r l B (F j (i+1)) ∧ Cost (u (i+1)) r l B (T j (i+1)))
    (hn : n ≤ M) (hs : M ≤ s) (g : Word A n → Direction)
    (hg : ∀ j, M ≤ j → j < s → ∀ h : n ≤ j,
      let E := Potential.Posterior.Envelope (u (i+1)) k r (D*exp (-(ρ*j)))
      E (projection hc p₀ a (Nat.le_succ_of_le h) g -
          crop (Nat.le_succ j) (projection hc p₀ a h g)) ∧
      E (change hc p₀ a b (Nat.le_succ_of_le h) g -
          crop (Nat.le_succ j) (change hc p₀ a b h g))) :
    |coeff k (signed (fun j => T j i) (crop (hn.trans hs) g)) -
      (coeff k (signed (fun j => T j (i+1)) (crop hs (projection hc p₀ a hn g))) +
       coeff k (weighted (Update.average p₁ s) (fun j => F j (i+1)) (crop hs (change hc p₀ a b hn g))))| ≤
      2*(((k:ℝ)+1)*(D*(B*(2^l*Reverse.mass l c*exp (-(c*M)))))) := by
  have hv := cut hr (zero_le_one.trans hB) hD hc' hρ (T := fun j => T j (i+1))
    (fun j hj => (hf j hj).2) hn hs (fun j h => projection hc p₀ a h g)
    (fun j hj hj' h => (hg j hj hj' h).1)
  have hw := cut_cost p₁ hr hB hD hc' hρ (F := fun j => F j (i+1))
    (fun j hj => (hf j hj.le).1) hn hs (fun j h => change hc p₀ a b h g)
    (fun j hj hj' h => (hg j hj hj' h).2)
  rw [series hc hκ hu Y F V T i ht k he,map_add,add_sub_add_comm,two_mul]
  exact (abs_add_le _ _).trans (add_le_add hv hw)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Backward
end
