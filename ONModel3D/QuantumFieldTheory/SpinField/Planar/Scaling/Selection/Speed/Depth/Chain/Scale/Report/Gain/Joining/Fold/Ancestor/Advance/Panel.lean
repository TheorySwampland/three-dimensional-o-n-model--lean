module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Common
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Local
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Read a local test on a fixed member of the moving family of finite panels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open scoped Classical

namespace Advance

open Filter Finset MeasureTheory NonGaussian Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
open Actual.Update (Layers central vary)
open Chain.Scale.Report.Gain.Carrier (Decays)
open scoped Classical

open Meet.Green (discount discount_pos discount_one)
open Meet.Reading (positive Hilbert)
open Recovery.Letter.Restart.Symmetry (Group3)
open Chain.Scale.Report.Gain.Carrier (advance)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Actual.Jet (Fields Laws Solvers Engine Stage Tame input following layers factor_pos maximum maximum_pos factor_le)
open Selection.Speed.Depth.Radial.Magnetic.Word.Arm (Sampling)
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

variable (b : Actual.Jet.Series l R β hc hκ hq hh D hN hs u w₀ r₀ Y F)

open Recovery.Letter (Word)
open Posterior (crop Envelope)
open Update.Ring (Step)

def panel_read (hκ : 0 < κ) (hq : ∀ s i, Lower (q s i) κ) (F : Laws A X S)
    (s : ℕ) (x : X) (i : ℕ) {n : ℕ} (hn : n ≤ S s) (g : Word A n → Direction) :=
  weighted (Update.average (positive (hq s i) hκ) (S s)) (fun d => F s x d i) (crop hn g)

omit [Nonempty A] [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem read_crop (s : ℕ) (x : X) (i : ℕ) {n M : ℕ} (hn : n ≤ M) (hs' : M ≤ S s)
    (g : Word A n → Direction) :
    panel_read hκ hq F s x i hs' (crop hn g) =
      panel_read hκ hq F s x i (hn.trans hs') g := rfl

include b in
theorem law_step (k : ℕ) :
    ∀ᶠ s in l, ∀ x i, i < 2*R s → ∀ j < k,
      Interior.defect hc hκ (hq s) (F s x j) (layers hκ (hq s) (Y s x) j) i =
        (Jet.source hc hκ (hq s) (Y s x) (F s x) j i).2 := by
  filter_upwards [(eventually_all_finset (range k)).mpr
    fun j _ => (b.stage j).equations b.built] with s he x i hi j hj
  exact (he j (mem_range.mpr hj) x).2.1 i hi

end Advance


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor
end
