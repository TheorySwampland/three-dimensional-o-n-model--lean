module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Middle.Pinned.Select
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Middle.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Middle.Bundle
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Price the whole unchanged part at one fixed moment. Only one possible near point and the guarded test need pointwise bounds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Middle.Pinned

open Critical Filter Finset Network Reference TreeJet WordJet
open Network.Flow.Mark (Book)
open Survey (Index shell thickness)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Carrier.Balance (crop)
open Actual.Ancestor (BoundedJet)
open Relay.Truncate (baseline)
open Real (exp)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m g s j k : ℕ} {S : Finset Site} {c : Site}
    {U : ℤ → Reference.Expansion ℕ A X} {K : Channel (width m) A}
    {p : List Signal.Mark} {mark : Fin 2 → A → ℝ}
local notation "Y₀" => shell m g (thickness 4 j)

open Chain.Scale.Report.Gain.Carrier.Balance (Moment)
open Survey (district)

variable {P D r : ℕ} {H G J : ℝ} {T : Finset Signal.Mark}
    (hr : Expense.Record K g j p)
    (h : Survey.sites K (shell m g (thickness 4 j)) p ⊆ S)
    (hb : Baseline U s (-(j:ℤ))) (x : X)
    (hc : Consistent U s (-(j:ℤ)))
local notation "H₀" => thickness 4 j
local notation "Q₀" => TreeJet.table hb S x
local notation "L₀" => fun i : Index p => Middle.leg K g mark hb S x c (p.get i)
local notation "L₁" => fun i : Index p => Density.Graph.Measure.pinned K g mark hb S x c T (p.get i)
local notation "M₀" => signal h mark U s j x
local notation "zone₀" => (StatisticalMechanics.move c (box r) : Set Site)

variable {Z : ℝ}
    (hu : Units U mark s j k x p G)
    (hp : Subwords hb x h mark k 576 Z)

include hp in
theorem subproduct (hZ : 0 ≤ Z) (E : Finset (Index p)) :
    BoundedJet (baseline Q₀) k 576 Z (retained h mark U s x E) := by
  rw [← unchanged h mark x E]
  exact Condition.reported _ _ hZ (hp E)

include hr hc hu hp

set_option maxHeartbeats 1600000 in
theorem residual (hZ : 0 ≤ Z) (hG : 0 ≤ G) (E : Finset (Index p)) :
    BoundedJet (baseline Q₀) k 288 (Z*exp (G*j)) (∏ i ∈ E, (L₀) i) := by
  by_cases hd : ∀ i ∈ E, distant g c (p.get i)
  · rw [exterior_product hr h mark x hb hc E hd]
    have hv : BoundedJet (baseline Q₀) k 576 (exp (G*j)) 1 :=
      Moment.uniform _ _ (Real.exp_pos _).le fun _ => (abs_of_nonneg (apply_nonneg ..)).trans_le
        ((test_one ..).trans_le (Real.one_le_exp_iff.mpr (by positivity)))
    simpa only [Pi.one_apply,mul_one] using (subproduct h hb x hp hZ E).product (r := 288) hv
  push Not at hd
  obtain ⟨i,hi,hd⟩ := hd
  have he (b) (ht : b ∈ E.erase i) := others_distant hr.parcel.gaps.2.2.1 hd (mem_erase.mp ht).1
  have hf : Middle.leg K g mark hb S x c (p.get i) = M₀ i :=
    (leg_eq hr h mark x hb i).trans (ite_eq_right hd)
  rw [← prod_erase_mul E (L₀) hi,exterior_product hr h mark x hb hc (E.erase i) he,hf]
  have hm : BoundedJet (baseline Q₀) k 576 (exp (G*j)) (M₀ i) :=
    Moment.uniform _ _ (Real.exp_pos _).le fun _ => (abs_of_nonneg (apply_nonneg ..)).trans_le
      (hu i _)
  exact (subproduct h hb x hp hZ (E.erase i)).product (r := 288) hm

theorem tested (hZ : 0 ≤ Z) (hG : 0 ≤ G) (E : Finset (Index p))
    (Y : (↥S → A) → Direction) (hy : Guard k 1 zone₀ Y (exp (H*j))) :
    BoundedJet (baseline Q₀) k 144 (Z*exp (G*j)*exp (H*j))
      ((∏ b ∈ E, (L₀) b)*Y) := by
  have hs : BoundedJet (baseline Q₀) k 288 (exp (H*j)) Y :=
    Moment.uniform _ _ (Real.exp_pos _).le fun y => (abs_of_nonneg (apply_nonneg ..)).trans_le
      (hy.bound y)
  exact (residual hr h hb x hc hu hp hZ hG E).product (r := 144) hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Middle.Pinned
end
