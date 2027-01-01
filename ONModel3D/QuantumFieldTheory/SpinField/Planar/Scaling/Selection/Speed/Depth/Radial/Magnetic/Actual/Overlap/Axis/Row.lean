module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Polynomial.Equation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Pair

/-! On both physical windows read every positive homogeneous term of the
finite polynomial against one continuous functional. -/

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

def readout {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (p : E →L[ℝ] ℝ) (T : FormalMultilinearSeries ℝ X E) (x : X) :=
  ∑ d ∈ range k, p (T (d+1) (fun _ => x))

include h in
theorem central_polynomial (k : ℕ) :
    ∀ᶠ s in g, ∀ x : X, ∀ p : Test.Dual A →L[ℝ] ℝ,
      p (Reverse.extend (∑ d ∈ range k, F s x d (R s))) =
        readout k p (measured_rows (Jet.row R F) s).terms x := by
  have hp := h.priced (z := fun s _ => q s (R s)) (.of_forall fun _ => rfl)
  have he := (eventually_all_finset (range k)).mpr fun d _ => hp.unit d
  filter_upwards [he] with s hs x p
  rw [map_sum,map_sum,readout]
  exact sum_congr rfl fun d hd => congrArg p
    (Ray.diagonal (directions X) (Jet.row R F s) (hs d hd) (h.graded s d) x).symm

include h hR

theorem following_polynomial (k : ℕ) :
    ∀ᶠ s in g, ∀ x : X, ∀ p : Test.Dual A →L[ℝ] ℝ,
      p (Reverse.extend (∑ d ∈ range k, F s x d (R s+1))) =
        readout k p (following R F s) x := by
  have he := (eventually_all_finset (range k)).mpr fun d _ => following_diagonal h hR d
  filter_upwards [he] with s hs x p
  rw [map_sum,map_sum,readout]
  exact sum_congr rfl fun d hd => congrArg p (hs d hd x).symm

theorem axis_polynomial (k : ℕ) :
    ∀ᶠ s in g, ∀ (x : X) (t : ℝ),
      Reverse.center D hN (hs s) (∑ d ∈ range k, F s (t • x) d (R s+1)) =
        curve k (axis D R F s) x t := by
  have he := (eventually_all_finset (range k)).mpr fun d _ => axis_diagonal h hR d
  filter_upwards [he] with s hv x t
  rw [← Polynomial.Series.identify h,Polynomial.row,map_sum,curve]
  refine sum_congr rfl fun d _ => ?_
  rw [map_smul,hv d.val (mem_range.mpr d.isLt) x]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap
end
