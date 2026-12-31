module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet.Curve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Ring.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Reverse.Center

/-! A single direction of a moving jet. Estimates hold on the full
finite time interval. Only the forward residual requires distance
from the left endpoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet

open Filter Finset Reference MeasureTheory
open Meet.Reading (Hilbert positive)
open Meet.Green (discount)
open Chain.Scale.Report.Gain.Carrier (advance)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Real (exp)
open scoped Classical RealInnerProductSpace Topology

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m N : ℕ} {K : Channel (width m) A} {κ : ℝ}
    {q : ℕ → ℕ → Letters A} {S : ℕ → ℕ}

structure Axis (l : Filter ℕ) (R : ℕ → ℕ) (β : Group3 →* Equiv.Perm A)
    (hc : Meet.Mixing.Interior K) (hκ : 0 < κ)
    (hq : ∀ s i, Lower (q s i) κ) (hh : ∀ s i, Homogeneous (q s i))
    (D : Detector A X) (hN : D.sites ⊆ box N) (hs : ∀ s, N ≤ S s) (x : X)
    (Y : ∀ s, Field (q s)) (F : ∀ s, Law A (S s)) : Prop where
  forward : ∀ n k : ℕ, 2 ≤ k → ∃ d > (0:ℝ), ∀ γ > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ s in l,
    ∀ i ≤ 2*R s, Source.Bound (q s i) k d (C*discount γ (i-R s)) (Y s n i)
  backward : ∀ n, ∃ k a : ℕ, 2 ≤ k ∧ ∀ γ > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ s in l,
    ∀ i ≤ 2*R s, Reverse.Cost (q s i) k a (C*discount γ (i-R s)) (F s n i)
  symmetric : ∀ n, ∀ᶠ s in l, ∀ i ≤ 2*R s,
    Update.Invariant β (layers hκ (hq s) (Y s) n i)
  centered : ∀ n, ∀ᶠ s in l, ∀ i ≤ 2*R s,
    ⟪(Hilbert.tests (q s i)).one,Y s n i⟫ = 0
  error : ∀ n k : ℕ, 2 ≤ k → ∃ d > (0:ℝ), ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ s in l,
    ∀ i < 2*R s, R s ≤ 2*i → ∀ ht : K.push (q s i) = q s (i+1),
    Source.Bound (q s (i+1)) k d (C*exp (-(c*R s)))
      (Y s n (i+1) - (advance (hh s i) (positive (hq s i) hκ) ht (Y s n i) +
        summed (q s (i+1)) (source hc hκ (hq s) (Y s) (F s) n i).1))
  step : ∀ n, ∀ᶠ s in l, ∀ i < 2*R s,
    Interior.defect hc hκ (hq s) (F s n) (layers hκ (hq s) (Y s) n) i =
      (source hc hκ (hq s) (Y s) (F s) n i).2
  calibrated : ∀ n, ∀ᶠ s in l, Reverse.center D hN (hs s) (F s n (R s)) =
    if n = 0 then x else 0

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet
end
