module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Center.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Center.Spatial

/-! After moving centering the reverse step holds exactly at every occupied time in the interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential

open Filter Finset MeasureTheory NonGaussian Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Update (Layers central vary)
open Chain.Scale.Report.Gain.Carrier (Decays)
open scoped Classical

open Meet.Green (discount discount_pos)
open Meet.Reading (positive Hilbert)
open Recovery.Letter.Restart.Symmetry (Group3)
open Chain.Scale.Report.Gain.Carrier (advance)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Actual.Jet (Fields Laws Solvers Engine Stage Tame input following layers factor_pos maximum maximum_pos factor_le)
open Word.Arm (Sampling)
open Real (exp)
open scoped RealInnerProductSpace Topology

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {N m n k : ℕ}
    {K : Channel (width m) A} {κ r r₀ : ℝ}
    {β : Group3 →* Equiv.Perm A} {hc : Meet.Mixing.Interior K} {hκ : 0 < κ}
    {D : Detector A X} {hN : D.sites ⊆ box N} {u : ∀ n, Sampling X (n+1)}
    {q : ℕ → ℕ → Letters A} {hq : ∀ s i, Lower (q s i) κ} {hh : ∀ s i, Homogeneous (q s i)}
    {l : Filter ℕ} {R S : ℕ → ℕ} {hs : ∀ s, N ≤ S s}
    {Y V : Fields X q} {F T : Laws A X S} {w₀ w : Solvers q S X} {ξ : X}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {η : ℝ}

set_option maxHeartbeats 900000

namespace Center

variable (b : Actual.Jet.Series l R β hc hκ hq hh D hN hs u w₀ r₀ Y F)
    (h : Column l R β hc hκ hq hh D hN hs ξ Y F V T)


omit [Nonempty A] [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem offset (s : ℕ) (x : X) (n i : ℕ) :
    Offset (layers hκ (hq s) (corrected hκ hq F V s x) n i)
      (layers hκ (hq s) (V s x) n i) :=
  Offset.canonical (positive (hq s i) hκ) (V s x n i) (scalar hκ hq F V s x n i)

omit [Nonempty A] [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem same_source (s : ℕ) (x : X) (n i : ℕ) :
    source hc hκ (hq s) (Y s x) (F s x) (corrected hκ hq F V s x) (T s x) n i =
      source hc hκ (hq s) (Y s x) (F s x) (V s x) (T s x) n i :=
  source_equal hc hκ (hq s) (fun j => offset s x j i) _ _ _ n

include h in
theorem reverse (n : ℕ) :
    ∀ᶠ s in l, ∀ x, ∀ i < 2*R s, K.push (q s i) = q s (i+1) →
      Interior.defect hc hκ (hq s) (T s x n)
        (layers hκ (hq s) (corrected hκ hq F V s x) n) i =
        (source hc hκ (hq s) (Y s x) (F s x) (corrected hκ hq F V s x) (T s x) n i).2 := by
  filter_upwards [h.equations n] with s he x i hi ht
  rw [same_source]
  refine Eq.trans ?_ ((he x).2.1 i hi)
  exact defect_equal hc hκ (hq s) ht (offset s x n i) _

end Center

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
end
