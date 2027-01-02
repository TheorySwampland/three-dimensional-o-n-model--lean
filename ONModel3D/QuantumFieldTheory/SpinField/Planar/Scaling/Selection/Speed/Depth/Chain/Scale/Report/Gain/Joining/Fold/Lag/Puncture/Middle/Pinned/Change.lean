module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Middle.Pinned.Product
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Transfer designated points by testing the finite difference against the entire unchanged factor and the protected output. -/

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

def cost (J G H : ℝ) := J+1+G+max H 0

theorem price (J G H : ℝ) (j : ℕ) :
    exp (J*1*j)*exp (1*j)*exp (G*j)*exp (H*j) ≤ exp (cost J G H*j) := by
  rw [← Real.exp_add,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  unfold cost
  linarith only [mul_le_mul_of_nonneg_right (le_max_left H 0) (Nat.cast_nonneg (α := ℝ) j)]

theorem lifted (hJ : 1 ≤ J) (hu : Units U mark s j k x p G) :
    Units U mark s j k x p (cost J G H) := by
  intro i z
  refine (hu i z).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_
    (Nat.cast_nonneg _)))
  unfold cost
  linarith only [hJ,le_max_right H 0]

local notation "E₀" => targets g c p T
local notation "Z₀" => exp (J*1*j)*exp (1*j)
local notation "V₀" => exp (cost J G H*j)

include hr hc in
set_option maxHeartbeats 2400000 in
theorem compare (hG : 0 ≤ G) (hu : Units U mark s j k x p G)
    (hp : Subwords hb x h mark k 576 Z₀)
    (hz : ∀ i : Index p, 4*(r:ℝ) ≤ ‖c-(p.get i).1‖)
    (hT : T.card ≤ P)
    (ht : ∀ E : Finset (Index p), E.card ≤ P →
      ∀ O : (↥S → A) → Direction, BoundedJet (baseline Q₀) k 144 V₀ O →
      (∀ i ∈ E, Local (district m g H₀ (p.get i) H₀ : Set Site)ᶜ O) →
      testNorm k 1 ((Q₀).law (O * ∏ i ∈ E, M₀ i) -
        (Q₀).law (O * ∏ i ∈ E, (L₀) i)) ≤ exp (-(D:ℝ)*j))
    (Y : (↥S → A) → Direction) (hy : Guard k 1 zone₀ Y (exp (H*j))) :
    testNorm k 1 ((Q₀).law ((∏ i, (L₀) i)*Y) - (Q₀).law ((∏ i, (L₁) i)*Y)) ≤
      exp (-(D:ℝ)*j) := by
  let O := (∏ i ∈ univ \ E₀, (L₀) i) * Y
  have ho : BoundedJet (baseline Q₀) k 144 V₀ O :=
    (tested (c := c) hr h hb x hc hu hp (by positivity) hG (univ \ E₀) Y hy).mono
      (price J G H j)
  have hv := ht E₀ ((count hr).trans hT) O ho (external hr h hb x hz Y hy)
  have he : (∏ i, (L₀) i) * Y = O * ∏ i ∈ E₀, (L₀) i := by
    rw [← prod_sdiff (f := L₀) (subset_univ E₀)]
    exact mul_right_comm ..
  have hf : (∏ i, (L₁) i) * Y = O * ∏ i ∈ E₀, M₀ i := by
    rw [split hr h hb x]
    exact mul_right_comm ..
  rw [he,hf,← neg_sub,map_neg_eq_map]
  exact hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Middle.Pinned
end
