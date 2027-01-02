module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Direction.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Joint.Narrow
import Mathlib.Tactic.Ring

/-! Use the actual measured density and a larger panel to estimate the difference of two observations of one signed insertion. -/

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

theorem cost_nested (ha : PositiveScale l α) (k P : ℕ) (hC : 0 ≤ C₀) :
    ∃ D ≥ (0:ℝ), ∀ᶠ s in l,
      2*(factor α C₀ s * (((k:ℝ)+1)*tolerance α D s)*factor α C₀ s) ≤ α s ^ P := by
  have hr := Shift.Scale.positive l α hC
  have ht := Shift.Scale.constant ha (by positivity : 0 ≤ (k:ℝ)+1)
  obtain ⟨E,hE,he⟩ := Insert.pay ha
    (((Shift.Scale.constant ha (by norm_num : (0:ℝ) ≤ 2)).mul hr).mul (ht.mul hr))
    (Nat.cast_nonneg (α := ℝ) P)
  refine ⟨E,hE,?_⟩
  filter_upwards [he,ha.pos] with s hs hp
  exact le_trans (le_of_eq (by unfold factor; ring)) (hs.trans (Lattice.accuracy hp P))

open WordJet WordJet.Refine WordJet.Shield

theorem measured_nested (hn : n ≤ S t) (hb : 0 < b)
    (h : Measured hκ p.lower p.F t x i hn k b C₀)
    {f : Test A n} (hf : ∀ y, |f y| ≤ 1)
    {Y V : Word A n → Direction}
    (hg : Potential.Posterior.Envelope (p.q t i) k b E (Y - V)) :
    testNorm k 1 (pair (panel_read hκ p.lower p.F t x i hn) f Y -
      pair (panel_read hκ p.lower p.F t x i hn) f V) ≤
      2*(C₀ * (((k:ℝ)+1)*E) * C₀) := by
  have he := Insert.perturb h hf (hg.jet (positive (p.lower t i) hκ) hb)
  simp only [Insert.covariance,Insert.rows_read] at he
  exact he

theorem lifted_nested {u v' : ℕ} (hu : u ≤ v') (hv : v' ≤ n)
    {Y : Word A v' → Direction} {V : Word A u → Direction}
    (hg : Potential.Posterior.Envelope (p.q t i) k b E (Y - crop hu V)) :
    Potential.Posterior.Envelope (p.q t i) k b E (crop hv Y - crop (hu.trans hv) V) :=
  hg.lifted hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Panel
end
