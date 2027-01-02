module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Estimate.Covariance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Weight.Segment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Decay.Coefficient
import Mathlib.Tactic.Positivity

/-! A common bound on full posterior operators along the measured segment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Estimate

open Filter Finset Reference MeasureTheory NonGaussian
open Actual
open Actual.Update.Power (Pair extract)
open Actual.Jet (point layers following Tame input Fields Laws Solvers)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Reading (positive)
open Meet.Green (discount discount_pos)
open Potential.Posterior (Uniform Envelope)
open Arm (Sampling)
open Real (exp)
open scoped Classical

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {N m : ℕ}
    {K : Channel (width m) A} {κ r₀ : ℝ}
    {β : Group3 →* Equiv.Perm A} {hc : Meet.Mixing.Interior K} {hκ : 0 < κ}
    {D : Detector A X} {hN : D.sites ⊆ box N} {u : ∀ n, Sampling X (n+1)}
    {q : ℕ → ℕ → Letters A} {hq : ∀ s i, Lower (q s i) κ} {hh : ∀ s i, Homogeneous (q s i)}
    {l : Filter ℕ} {R S : ℕ → ℕ} {hs : ∀ s, N ≤ S s}
    {Y V : Fields X q} {F T : Laws A X S} {w : Solvers q S X} {ξ : X}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {η : ℝ}

variable (b : Jet.Series l R β hc hκ hq hh D hN hs u w r₀ Y F)
    (ht : ∀ᶠ s in l, ∀ i < 2*R s, Update.Ring.Step ν hc (q s i) (q s (i+1)) η)

local notation "p" => (fun s i => positive (hq s i) hκ)
local notation "U" => (fun s (x : X) i => point hκ (hq s) (Y s x) (F s x) i)

open Actual.Ancestor (BoundedJet)
open Recovery.Layer.Band.Tree (combine)
open Backward (kernel)
open Potential.Posterior (tableAt background)

include b ht in
theorem segment_bound (k r : ℕ) (hr : 0 < r) :
    ∃ a : ℕ, ∃ C ≥ (1:ℝ), ∀ᶠ s in l, ∀ x, ‖x‖ ≤ 1 → ∀ i < R s, ∀ M : ℕ,
      Limit (q s (R s+i)) (q s (R s+i+1)) k r (price k (C*(1+M)^a*exp i))
        (kernel hc (p s (R s+i)) (U s x (R s+i)) M) := by
  let u := max (2*(2*r)) ((k+1)*(2*r))
  obtain ⟨a,h⟩ := Actual.Ancestor.Advance.Weight.segment b k u
    (by unfold u; positivity)
  obtain ⟨C,hC,h⟩ := h 1 one_pos
  refine ⟨a,C,hC,?_⟩
  filter_upwards [h,ht] with s h ht x hx i hi M f E hf
  have hw : BoundedJet (tableAt (m := m) (p s (R s+i)) M) k u (C*(1+M)^a*exp i)
      (background (U s x (R s+i)) m M) := by
    have hw := (h x hx (z := 0) (i := i) (t := i) (M := M)
      (by decide) (by omega) le_rfl (combine M m) le_rfl).1
    simpa only [Nat.add_zero,one_mul] using! hw
  exact rough hc (p s (R s+i)) (p s (R s+i+1)) (U s x (R s+i)) hr (ht (R s+i) (by omega)).push
    (Actual.Ancestor.Decay.lower hw le_rfl (by positivity) (le_max_left ..))
    (Actual.Ancestor.Decay.lower hw le_rfl (by positivity) (le_max_right ..)) hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Estimate
end
