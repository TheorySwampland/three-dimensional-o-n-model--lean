module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Panel.Leg
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Panel.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Joint.Payment

/-! Take the real denominator at the actual time of the local word. Its bound and the measured signed coefficient prices pay the normalization of every leg simultaneously. -/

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

open Meet.Mixing (mean)
open Meet.Reading (Sample)
open Meet.Taylor (table)
open Survey (Index)
open Actual.Ancestor.Insert (rows Measures)
open Critical (mem_box_norm)

theorem axis_inside {d : ℕ} (hd : d ≤ n) : pairSites d ⊆ box n := by
  apply Finset.insert_subset_iff.mpr
  refine ⟨mem_box_norm.mpr (by rw [norm_zero]; exact Nat.cast_nonneg _),singleton_subset_iff.mpr ?_⟩
  apply mem_box_norm.mpr
  refine le_trans ?_ (Nat.cast_le.mpr hd)
  apply mem_box_norm.mp
  rw [StatisticalMechanics.PhaseDiagram.Pressure.box_mem_iff]
  intro i
  by_cases hi : i = 0
  · subst i
    simp [Survey.axis]
  simp [Survey.axis,Pi.single_eq_of_ne hi]

omit [Nonempty A] in
theorem measured_equal {q₁ q₂ : Letters A} (hq : q₁ = q₂)
    (h₁ : ∀ s w, 0 < entries q₁ s w) (h₂ : ∀ s w, 0 < entries q₂ s w)
    {N : ℕ} (F : ℕ → Reverse.Row A N) (hn : n ≤ N) :
    Measures (table q₁ h₁ (box n)) k b E (rows h₁ F hn) →
      Measures (table q₂ h₂ (box n)) k b E (rows h₂ F hn) := by
  subst q₂
  exact id

def RealLeg (q : Letters A) (mark : Fin 2 → A → ℝ) (d : ℕ) (D : ℝ) : Prop :=
  0 < mean q (pairSites d) (pairTest mark d) ∧
    (Real.sqrt (mean q (pairSites d) (pairTest mark d)))⁻¹ ≤ D

variable [FiniteDimensional ℝ X]
    (z : ℝ) (a : Fin 2 → A → ℝ) (ha : ∀ i x, |a i x| ≤ 1)
    {U : ℝ}

include ha in
theorem marked_bound {t : ℕ} (ht : p.q t (p.R t) = Z t)
    (hd : Displays (measured_rows (Jet.row p.R p.F) t) (Jet.row p.R p.F t) k)
    (x : X) (hn : n ≤ S t) (hm : Measured hκ p.lower p.F t x (p.R t) hn k b C₀)
    (u : List Signal.Mark)
    (hh : ∀ i : Index u, let d := (u.get i).2.1
      d ≤ n ∧ RealLeg (Z t) (scaled z a) d U) :
    testNorm k 1 (normalized p z a u t x) ≤ |z| ^ u.length * (fee k (z^2*C₀) U)^u.length := by
  let Q₀ := Actual.Test.sample (Z t) (positive (p.hz t) hκ)
  have he : Measures (table (Z t) Q₀.positive (box n)) k b C₀
      (rows Q₀.positive (fun i => p.F t x i (p.R t)) hn) := measured_equal (k := k) (b := b) (E := C₀) ht
    (positive (p.lower t (p.R t)) hκ) Q₀.positive (fun i => p.F t x i (p.R t)) hn hm
  exact normalized_product z a ha u hd Q₀ x hn he
    (fun i => ⟨axis_inside (hh i).1,(hh i).2⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Panel
end
