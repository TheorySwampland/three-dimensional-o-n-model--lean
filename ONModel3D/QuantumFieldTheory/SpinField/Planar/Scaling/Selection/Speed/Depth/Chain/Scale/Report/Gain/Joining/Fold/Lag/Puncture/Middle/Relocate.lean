module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Middle.Bundle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Local.Response
import Mathlib.Tactic.Ring

/-! A smaller ring reads the same original magnetic point. Conditional replacement leaves the uncut insertion in the exterior factor. -/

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

variable [Nonempty A]
    (hb : Baseline U s (-(j:ℤ)))
    (hv : StatisticalMechanics.move c (box (j^2)) ⊆ S)
    (V : (↥(box (j^2)) → A) → Direction)
local notation "Q₀" => TreeJet.table hb S x
local notation "Z₁" => Relay.center Q₀ (V ∘ crop hv)
local notation "O₀" => retained h mark U s x E₀

theorem substitute {I : Type} [Fintype I] {P : Kernel (↥S → A) I}
    {Q : Model (↥S → A)} {W D : Set Site} {M Y Z : (↥S → A) → Direction}
    (t : Condition.Test Q P W D k R) (hm : Local W M) (hy : Local D Y) (hz : Local D Z)
    (hm' : Condition.Strong Q k R M) (hy' : Condition.Strong Q k R Y)
    (hz' : Condition.Strong Q k R Z) :
    testNorm k 1 (Q.law (Y * (M*Z)) - Q.law (Y * report P (Condition.forecast Q P M) * Z)) ≤
      R⁻¹ := by
  have hh := t.apply hm (Condition.functions_mul hy hz) (hm'.moderate t.one)
    (hy'.mul hz') (.inl rfl)
  rw [Condition.difference,Condition.report_one,one_mul,one_mul] at hh
  rwa [show Y * (M*Z) = M * (Y*Z) by ring,
    show Y * report P (Condition.forecast Q P M) * Z =
      report P (Condition.forecast Q P M) * (Y*Z) by ring]

include hr hσ hw ht in
omit [Nonempty A] in
theorem retained_local (L : Strip H₀) :
    Local (district m g₁ H₀ v₀ L.outer : Set Site)ᶜ O₀ := by
  rw [← unchanged]
  intro y z he
  have hl := Density.Still.selected_located
    (U := ↑(district m g₁ H₀ v₀ L.outer)) h E₀ (fun b hb _ hx hy =>
      disjoint_left.mp (other_district hr hσ hw ht (mem_erase.mp hb).1) hx
        (Survey.district_mono m g₁ H₀ v₀ L.right hy))
  have hp := hl y z he
  simp only [report,hp]

include hr hσ hw hd in
set_option maxHeartbeats 2100000 in
theorem relocate (hq : Condition.Rule Q₀ K B j k R)
    (hB : Layout.budget m 1 ≤ B) (hS : S ⊆ box (Probe.size B j))
    (hm : Condition.Strong Q₀ k R M₀)
    (ho : Condition.Strong Q₀ k R O₀)
    (hv' : Condition.Strong Q₀ k R Z₁) :
    testNorm k 1 ((Q₀).law (O₀ * (M₀*Z₁)) -
      (Q₀).law (shifted hb h mark x σ W i U₀ * Z₁)) ≤ R⁻¹ := by
  let L := Strip.inset H₀
  have hQ := Condition.assigned hq hB hS ht hs (only v₀) L
  have hm' : Local ↑(district m g₁ H₀ v₀ L.inner) M₀ :=
    site_local U h mark x s i _ (Strip.position m g₁ H₀ v₀ L)
  have hz' := centered_local Q₀ hv V (district m g₁ H₀ v₀ L.outer : Set Site)ᶜ
    (fun _ ha hx => disjoint_left.mp
      (distant_disjoint (i := only v₀) ht (reduced_distant hd)) ha
        (Survey.district_mono m g₁ H₀ v₀ L.right hx))
  exact substitute hQ hm' (retained_local hr h mark x hσ hw ht L) hz' hm ho hv'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Middle
end
