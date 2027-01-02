module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Middle.Recovery
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Middle.District
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Local.Panel
import Mathlib.Tactic.Linarith

/-! An arbitrary transmitted test inside the insertion zone is exterior to the reduced district. The other letters are the original unaltered conditionals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Middle

open Critical Filter Finset Reference TreeJet
open Stress.Fixed.Construction.Mesh.Root.Block (width mem_move_box)
open Survey (Index shell thickness district)
open Relay.Positive (Range)
open Real (exp)
open scoped Classical Topology

variable {A : Type} [Fintype A] {m g j r : ℕ} {K : Channel (width m) A}
    {p : List Signal.Mark} {a : Signal.Mark} {σ W : ℝ} {c : Site}
    {i b : Index p}
local notation "H₀" => thickness 4 j
local notation "Y₀" => shell m g H₀
local notation "b₀" => (width m:ℝ)
local notation "g₁" => max g 16

open WordJet
open Density.Still (selected)
open Chain.Scale.Report.Gain.Carrier.Balance (crop)
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {s k B : ℕ} {S : Finset Site} {R : ℝ} {U : ℤ → Reference.Expansion ℕ A X}
    (hr : Expense.Record K g j p)
    (h : Survey.sites K (shell m g (thickness 4 j)) p ⊆ S)
    (mark : Fin 2 → A → ℝ) (x : X)
    (hσ : 0 < σ) (hw : 0 ≤ W)
    (ht : Expense.Record K (max g 16) j [reduced σ W (p.get i)])
    (hs : Survey.sites K (shell m (max g 16) (thickness 4 j)) [reduced σ W (p.get i)] ⊆ S)
    (hd : (p.get i).2.1 * exp (-σ*W) ≤ ‖c-(p.get i).1‖)
    (hi : ¬ distant g c (p.get i))
    (hz : ∀ i : Index p, 4*(r:ℝ) ≤ ‖c-(p.get i).1‖)
local notation "v₀" => reduced σ W (p.get i)
local notation "z₀" => (StatisticalMechanics.move c (box r) : Set Site)
local notation "Y₁" => ring m g j σ W (p.get i)
local notation "E₀" => (univ.erase i)
local notation "U₀" => Finset.Subset.trans (Entry.Single.within (Expense.Record.single ht (only v₀))) hs
local notation "R₀" => Entry.sample K Y₁ U₀
local notation "T₀" => Survey.panel K Y₀ mark p
local notation "L₀" => Profile.test U s (-(j:ℤ))
local notation "M₀" => signal h mark U s j x i


theorem zone (h : Expense.Record K g j p) (hd : distant g c (p.get i))
    (hr : 4*(r:ℝ) ≤ ‖c-(p.get i).1‖) :
    Disjoint (StatisticalMechanics.move c (box r)) (district m g H₀ (p.get i) H₀) := by
  refine disjoint_left.mpr fun x hxc hx => ?_
  have h₁ := Survey.district_distance h.base h.positive h.parcel.gaps.2.1
    (h.parcel.gaps.2.2.2 i).1 hx
  have h₂ := norm_sub_le_norm_sub_add_norm_sub c x (p.get i).1
  rw [norm_sub_rev c x] at h₂
  have h₃ : ‖x-c‖ ≤ r := (mem_move_box ..).mp hxc
  have h₄ : 3 * ‖c-(p.get i).1‖ ≤ 4 * ‖x-(p.get i).1‖ := by
    linarith only [h₂,h₃,hr]
  have h₅ : 0 < ((p.get i).2.1:ℝ) := (mul_nonneg (Nat.cast_nonneg _)
    (Nat.cast_nonneg _)).trans_lt (small_charge h i)
  unfold distant at hd
  linarith only [h₁,hd,h₅,mul_le_mul_of_nonneg_left h₄ (Nat.cast_nonneg (α := ℝ) g)]

variable (hb : Baseline U s (-(j:ℤ))) (hc : Consistent U s (-(j:ℤ)))
local notation "Q₀" => TreeJet.table hb S x
local notation "w₀" => fun b : Index p => leg K g mark hb S x c (p.get b)
local notation "f₀" => signal h mark U s j x
local notation "u₀" => Condition.predicted Q₀ (Density.Still.gate h) f₀

include hr in
theorem leg_eq (i : Index p) :
    (w₀) i = if distant g c (p.get i) then u₀ i else f₀ i := by
  exact leg_at K g mark hb S x c (p.get i)
    (h (Survey.included K Y₀ p i (by simp [Survey.support]))) ((hr.single i).within.trans h)

include hr hc in
theorem exterior_product (E : Finset (Index p)) (he : ∀ b ∈ E, distant g c (p.get b)) :
    ∏ b ∈ E, (w₀) b = retained h mark U s x E := by
  unfold retained
  rw [projected_product hb hc h mark x E]
  refine prod_congr rfl fun b ht => ?_
  exact (leg_eq hr h mark x hb b).trans (ite_eq_left (he b ht))

include hr hc hi in
theorem touching :
    (∏ b, (w₀) b) = retained h mark U s x E₀ * M₀ := by
  rw [← prod_erase_mul _ (w₀) (mem_univ i)]
  refine congrArg₂ (· * ·) (exterior_product hr h mark x hb hc E₀
    (fun _ hb => others_distant hr.parcel.gaps.2.2.1 hi (mem_erase.mp hb).1)) ?_
  exact (leg_eq hr h mark x hb i).trans (ite_eq_right hi)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Middle
end
