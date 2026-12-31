module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc.Slice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Detector

/-! A detector reading the original stationary variables at a
single upper width fixes all lower measured speeds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc

open Letter.Period Reference
open Magnetic.Germ (specialize sample)
open Magnetic.Print (scaled)
open Speed.Depth.Radial.Magnetic.Word.Profile (reduce)
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open MvPowerSeries Measured Module
open Separated (along speed)
open Filter
open scoped Matrix Topology

open Change (array array_read)
open Magnetic.Germ (variation formal)
variable {M n : ℕ}
variable {κ τ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Nonempty κ] [Fintype τ] [MeasurableSpace τ] [DiscreteMeasurableSpace τ]
    {N : Tuning κ} {r : ℕ} {F : Frame κ} {o : F.Tables} {V : Family → ℝ}
    {s : F.Solvable τ N r o V}
    {Z I : Fin r → MvPowerSeries (Fin r) ℝ} {X : Family → MvPowerSeries (Fin r) ℝ}
    {W : Matrix (Fin r) (Fin r) (Separated.Quotient Z M)}
    {η β : Wide} {x : (Fin r → ℝ) → Table.Map F.Tone}

def Reads (Z : Fin r → MvPowerSeries (Fin r) ℝ) (o : F.Tables)
    (X : Family → MvPowerSeries (Fin r) ℝ) (β : Wide)
    (D : Table.Map F.Tone → Fin r → ℝ) : Prop :=
  ∀ M (y : (Fin r → ℝ) → Table.Map F.Tone), AnalyticAt ℝ y 0 → y 0 = F.slice o β.width →
    (∀ t, sample Z M (fun z => y z t) = reduce Z M (scaled F X β.val t)) →
    ∀ i, sample Z M (fun z => D (y z) i) = reduce Z M (MvPowerSeries.X i)

def probeAt (s : F.Solvable τ N r o V) (η β : Wide)
    (D : Table.Map F.Tone → Fin r → ℝ) (y : Table.Map F.Tone) :=
  (fderiv ℝ D (F.widen η.val β.val y)).comp (s.flow η.val β.val y)

theorem probe_base (s : F.Solvable τ N r o V)
    (D : Table.Map F.Tone → Fin r → ℝ) (h : η.val ≤ β.val) :
    probeAt s η β D (F.slice o η.width) =
      (fderiv ℝ D (F.slice o β.width)).comp (s.flow η.val β.val (F.slice o η.width)) := by
  rw [probeAt,F.slice_widen s.steady η β h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc
end
