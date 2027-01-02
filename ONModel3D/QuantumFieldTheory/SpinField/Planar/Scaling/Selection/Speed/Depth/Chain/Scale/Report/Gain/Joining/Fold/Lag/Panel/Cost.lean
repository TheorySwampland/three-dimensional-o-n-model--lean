module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Panel.Nested

/-! The two cutoffs can vary independently above the square of the logarithmic window. The estimate is uniform over all displayed basis directions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Panel

open Filter Finset MeasureTheory NonGaussian Reference Asymptotics
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Critical
open Meet (window PositiveScale)
open Meet.Reading (positive Hilbert)
open Recovery.Layer.Band.Tree (combine le_combine)
open Chain.Scale.Report.Gain.Carrier.Balance (display)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Selection.Letter.Packet.Field (Model)
open Actual.Ancestor
open Actual.Ancestor.Shift.Scale (radius)
open Actual.Ancestor.Coordinate.Center (Native)
open Actual.Jet (Fields Laws)
open Real (exp)
open scoped Classical RealInnerProductSpace Topology

variable {A X : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {m : ℕ} {Q : FieldLaw 2} {Δ : ℝ} {v : Model Q Δ m A}
    {g l : Filter ℕ} {w α : ℕ → ℝ} {Z : ℕ → Letters A} {D : Detector A X}
    {κ : ℝ} {hκ : 0 < κ} {r : Route A (Recovery.Letter.Word A m)} {f : ℕ → Update.Layers A}
    {S j : ℕ → ℕ} {χ : ∀ s, ℕ → X → Reverse.Row A (S s)}
    {I : Type} [Fintype I] {p : Potential.Profile v g w Z D hκ r f S χ}
    {B : OrthonormalBasis I ℝ X}

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

open WordJet (testNorm Direction)
open PowerSeries (coeff C)
open Potential
open Actual.Ancestor.Insert (before after)
open Reverse (Test)


open Shift.Scale (factor)
open Posterior (Envelope crop)
open Actual.Ancestor.Insert (Measured tolerance pair)
open Advance (panel_read)
open Recovery.Letter (Word)

variable {n t k i b : ℕ} {x : X} {E C₀ : ℝ}

variable (d : Directions p B)

theorem cutoff (hj : Tendsto j l g) (ha : PositiveScale l α)
    (hr : window α =o[l] fun s => (p.R (j s):ℝ))
    (k b P : ℕ) :
    ∀ᶠ s in l, ∀ n ≤ radius α b s, ∀ hn : n ≤ S (j s),
      ∀ {u v₀ : ℕ} (hu : u ≤ v₀) (hv : v₀ ≤ n), window α s ^ 2 ≤ u →
      ∀ x, ‖x‖ ≤ 1 → ∀ z : I, ∀ f : Test A n, (∀ y, |f y| ≤ 1) →
      let G := fun N => Cell.value hκ p.lower (d.columnAt (B z)) (j s) x (p.R (j s)) N
      let L := panel_read hκ p.lower p.F (j s) x (p.R (j s)) hn
      testNorm k 1 (pair L f (crop hv (G v₀)) -
        pair L f (crop (hu.trans hv) (G u))) ≤ α s^P := by
  obtain ⟨r₁,hr₁,hp⟩ := Insert.paid (Insert.along_series p.series hj) ha hr k
  obtain ⟨M,hM,hroom⟩ := Advance.Forward.room ha b m 1
  obtain ⟨C,hC,hp⟩ := hp M hM
  obtain ⟨D₀,_,hc⟩ := cost_nested ha k P hC
  have ht (z : I) : ∀ᶠ s in l, ∀ x, ‖x‖ ≤ 1 → ∀ {u v₀ : ℕ} (hu : u ≤ v₀),
      window α s ^ 2 ≤ u →
      let G := fun N => Cell.value hκ p.lower (d.columnAt (B z)) (j s) x (p.R (j s)) N
      Potential.Posterior.Envelope (p.q (j s) (p.R (j s))) k r₁ (tolerance α D₀ s) (G v₀ - crop hu (G u)) := by
    obtain ⟨δ,hδ,A,hA,he⟩ := Insert.value_tail p.series (d.solved z) k r₁ hr₁
    filter_upwards [hj.eventually he,Insert.cut_price ha hr hA hδ D₀]
      with s hs hcost x hx u v₀ hu hn
    rw [d.columnAt_basis]
    exact (hs x hx (p.R (j s)) (by omega) hu).mono le_rfl (by omega)
      (hcost _ (by simp) u hn)
  filter_upwards [hroom,hp,hc,(eventually_all_finset (univ : Finset I)).mpr (fun z _ => ht z)]
    with s hs hpay hcost ht' n hn hN u v₀ hu hv hi x hx z f hf
  have hd := ((hs n hn).2.1.trans (Nat.div_le_self _ 4)).trans (le_combine _ m)
  have hh : Measured hκ p.lower p.F (j s) x (p.R (j s)) hN k r₁ (factor α C s) := hpay x hx hN hd (p.R (j s)) le_rfl (Nat.le_succ _)
  exact (measured_nested (p := p) hN (by omega : 0 < r₁) hh hf
    (lifted_nested (p := p) hu hv (ht' z (mem_univ _) x hx hu hi))).trans hcost

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Panel
end
