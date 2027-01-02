module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Middle.District
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Still.Moved
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Still.Retain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Local.Forecast
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Tower.Rows

/-! Reuse the one vacated slot in the terminal bundle. The uncut retained product is the exact report of the resulting kernel. -/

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

include hr hz in
def whole (he : ∀ i : Index p, distant g c (p.get i)) :
    Entry.Bundle K j (j*Entry.cost 1 j) z₀ᶜ (selected h univ) :=
  Density.Still.selected_bundle h hr univ (fun b _ => inside_zone hr (he b) (hz b)) le_rfl

include hz hd ht hs in
theorem single :
    Entry.Single K j (Entry.cost 1 j) S z₀ᶜ Y₁ := by
  have h₁ := ht.single (only v₀)
  exact ⟨h₁.depth,h₁.card,h₁.within.trans hs,
    inside_zone (i := only v₀) ht (reduced_distant hd) (hz i)⟩

include hr hz hσ hw hi hd in
def bundle :
    Entry.Bundle K j (j*Entry.cost 1 j) z₀ᶜ ((selected h E₀).join R₀) := by
  have he : (E₀).card + 1 ≤ j := by
    rw [card_erase_add_one (mem_univ i)]
    simpa [Index] using hr.parcel.count
  exact Density.Still.moved h hr E₀ (fun b hb =>
    inside_zone hr (others_distant hr.parcel.gaps.2.2.1 hi (mem_erase.mp hb).1) (hz b))
    he (single ht hs hd hz) fun b hb => other_ring hr hσ hw ht (mem_erase.mp hb).1

theorem unchanged (E : Finset (Index p)) :
    report (selected h E) (Density.Still.retained (K := K) (Y := Y₀) (w := p) mark L₀ x E) = retained h mark U s x E :=
  (Density.Still.values_selected mark L₀ x E h).symm

theorem moved (hb : Baseline U s (-(j:ℤ))) :
    let Q := TreeJet.table hb S x
    report ((selected h E₀).join R₀) (fun z =>
      Density.Still.retained (K := K) (Y := Y₀) (w := p) mark L₀ x E₀ z.1 * Condition.forecast Q R₀ M₀ z.2) =
      shifted hb h mark x σ W i U₀ := by
  dsimp only
  rw [← report_mul,unchanged]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Middle
end
