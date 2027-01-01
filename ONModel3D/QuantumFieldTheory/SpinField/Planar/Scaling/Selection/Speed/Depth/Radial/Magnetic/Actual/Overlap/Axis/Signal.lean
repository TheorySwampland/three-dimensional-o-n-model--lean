module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Axis.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Neighbor.Relative

/-! Use the same scalar on the polynomial of the first row and on the
detector curve that supplies the input of the second. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap

open Filter Finset Reference Meet Meet.Reading
open Jet (Series Fields Laws Solvers)
open Word.Arm (Sampling)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Ancestor.Coordinate (curve)
open scoped Classical

variable {A X : Type} [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [Nonempty A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {S R j : ℕ → ℕ}
    {m N : ℕ} {K : Channel (width m) A} {κ r : ℝ}
    {β : Group3 →* Equiv.Perm A} {hc : Meet.Mixing.Interior K} {hκ : 0 < κ}
    {D : Detector A X} {hN : D.sites ⊆ box N} {u : ∀ n, Sampling X (n+1)}
    {q : ℕ → ℕ → Letters A} {hq : ∀ s i, Lower (q s i) κ} {hh : ∀ s i, Homogeneous (q s i)}
    {l g : Filter ℕ} {hs : ∀ s, N ≤ S s}
    {Y : Fields X q} {F : Laws A X S} {w : Solvers q S X}
    (h : Series g R β hc hκ hq hh D hN hs u w r Y F)
    (hR : ∀ᶠ s in g, 1 ≤ R s)

open Neighbor (firstRow secondRow signal)
variable {y : ℕ → ℝ}

include h hR

set_option maxHeartbeats 1200000 in
theorem polynomial_pair (hj : Tendsto j l g) (hj' : Tendsto (Neighbor.next j) l g) (k : ℕ) :
    ∀ᶠ s in l, ∀ x : ℕ → X, ∀ z : X, ∀ t : ℝ, y s^16 • x s = t • z →
      ∀ p : Test.Dual A →L[ℝ] ℝ,
        p (Reverse.extend (firstRow F R j x y k s)) -
          p (Reverse.extend (secondRow F R j (signal D hN hs F R j x y k) k s)) =
        readout k p (following R F (j s)) (t • z) -
          readout k p (measured_rows (Jet.row R F) (j s+1)).terms
            (curve k (axis D R F (j s)) z t) := by
  filter_upwards [hj.eventually (following_polynomial h hR k),
    hj.eventually (axis_polynomial h hR k),hj'.eventually (central_polynomial h k)]
    with s h₁ h₂ h₃ x z t ht p
  rw [secondRow,h₃,signal,firstRow,Polynomial.Series.identify h,ht,h₁,h₂]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap
end
