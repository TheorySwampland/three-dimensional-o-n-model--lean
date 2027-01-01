module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Shift.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Exterior.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Couple.Layer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Report

/-! One fixed collection of density moments supports all later choices of accuracy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Shift

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open Reference
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (extract)
open Meet.Taylor (table)
open UniqueCFT.Report (Law)
open Actual.Update (Layers)
open scoped Classical

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {q : Letters A}
    {s k r n N M : ℕ} {v : Site} {d D c B δ : ℝ} {H : ℕ → Layers A}

open Filter Meet Real
open Chain.Scale.Report.Gain.Carrier (Decays)
open Chain.Scale.Report.Gain.Carrier.Balance (Barrier)
open Critical.Cut (box_subset)

def order (k r : ℕ) := (k+1)*((k+1)*(4*(r+32)))

def Screen (q : Letters A) (hq : ∀ S y, 0 < entries q S y) (c B : ℝ) : Prop :=
  ∀ N M : ℕ, 32 ≤ N → 32*N ≤ M → ∀ v : Site, ‖v‖ ≤ 1 →
    ∀ he : box (4*N-1) ⊆ box M,
      Barrier (table q hq (box M))
        (Exterior.mask (StatisticalMechanics.move v (box (N/2)))) (2*N+1) he
        (B * exp (-(c*((4*N-1:ℕ):ℝ))))

def Screened (l : Filter ℕ) (T : ℕ → ℕ) (q : ℕ → ℤ → Letters A)
    (hq : ∀ s i S y, 0 < entries (q s i) S y) : Prop :=
  ∃ c > (0:ℝ), ∃ B > (0:ℝ), ∀ᶠ s in l, ∀ i : ℤ, i.natAbs ≤ T s →
    Screen (q s i) (hq s i) c B

def Ready (l : Filter ℕ) (a : ℕ → ℝ) (T : ℕ → ℕ)
    (q : ℕ → ℤ → Letters A) (hq : ∀ s i S y, 0 < entries (q s i) S y)
    (U : ℤ → Reference.Expansion ℕ A X) (k : ℕ) : Prop :=
  ∀ B : ℕ, 1 ≤ B → ∃ B' : ℕ, B+1 ≤ B' ∧ ∃ r : ℕ, 2 ≤ r ∧
    ∃ d > (0:ℝ), ∃ D ≥ (0:ℝ), ∀ P : ℕ, ∀ᶠ s in l,
    ∀ i : ℤ, (i.natAbs:ℝ) ≤ B*window a s → i.natAbs ≤ T s → (i+1).natAbs ≤ T s →
    ∀ x : X, ‖x‖ ≤ 1 →
      let M := 4*⌈exp (B'*window a s)⌉₊
      let p := table (q s i) (hq s i) (box M)
      ∃ H : ℕ → Layers A, (∀ j < k, Decays (q s i) (order k r) d (exp (D*window a s)) (H j)) ∧
        BoundedJet p k 2 (exp (D*window a s)) (relative (q s i) (U i) s x (box M)) ∧
        Centered (q s i) (hq s i) (U i) s k x M H r (a s^P)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Shift
end
