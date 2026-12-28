module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Tag
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Tag.Target
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface

/-! The analytic update with its regularization is a single
translation-invariant private block channel. Its finite trees use
exactly the same sampling rule as the lattice comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Tagged

open Reference MeasureTheory Filter NonGaussian Stress Critical
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter Recovery.Layer.Band Recovery.Layer.Match
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)
open UniqueCFT.Report (Law)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {A J : Type} [Fintype A] [Fintype J] {q r : ℕ} {ψ : RealTest}
    {f : Piece.Row q r → RealTest} {R : Tag.Vector (Piece.Row q r) → Law A}
    {e : Tag.Gain} {m : ℕ} {freq z t : ℝ} {g : J → RealTest}

def update (ψ : RealTest) (f : Piece.Row q r → RealTest)
    (R : Tag.Vector (Piece.Row q r) → Law A) (e : Tag.Gain) (freq : ℝ)
    (g : J → RealTest) (m : ℕ) (z t : ℝ) : Channel (width m) (A × Tag.Bits) where
  cell := box m
  rule := Tag.update ψ f R e freq g m z t 0

theorem interior : Mixing.Interior (update ψ f R e freq g m z t) := by
  intro i hi k
  have hu : |i k| ≤ (m:ℤ) := abs_le.mpr ((box_mem_iff i m).mp hi k)
  simp only [width,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  omega

theorem same :
    Terminal.rule (interior (ψ := ψ) (f := f) (R := R) (e := e)
      (freq := freq) (g := g) (m := m) (z := z) (t := t)) =
      Tag.update ψ f R e freq g m z t := rfl

variable [MeasurableSpace A]
    {ε d : ℝ} (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : Tag.Fits ν ε f R e d) (hψ : Stair.Interior ψ)

theorem original (freq : ℝ) (L : ℕ) :
    sensor (tight h freq hψ) hS (boxUnit hν) L =
      Tag.ideal ν ψ f R h.continuous e freq L := by
  apply Tag.ideal_eq ν hS hψ h.zero
  intro σ i
  refine (Vector.sensor_read (Tag.tests ψ f) (Tag.channel e R freq)
    (Tag.channel_continuous e R freq h.continuous) (Tag.tests_zero hψ h.zero)
    hS (boxUnit hν) L σ i).trans ?_
  rw [box_factor]
  rfl

theorem matched {p : RealTest} {μ : FieldLaw 2} {c : Spacing}
    (hm : ∀ n : ℕ, ∀ᶠ L in joint hν S p μ c,
      Tag.Match ν d (Tree.iterate (Tag.update ψ f R e freq g m z t)
        (Tag.ideal ν ψ f R h.continuous e freq L) n).output
        (Tag.ideal ν ψ f R h.continuous e freq (Tree.combine (Tree.extent m n) L))) :
    Matched hν hS p μ c (K := update ψ f R e freq g m z t) interior (tight h freq hψ) d := by
  intro j _
  refine Eventually.of_forall fun n => ?_
  filter_upwards [hm n] with L hL
  dsimp only
  rw [same,original hν hS h hψ,original hν hS h hψ]
  exact hL.localAll _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Tagged
