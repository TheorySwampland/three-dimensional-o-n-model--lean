module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Spatial.Combine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Posterior.Series
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The posterior coefficients of the same moving law satisfy the two-moment
bounds uniformly over the realized segment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Spatial

open Filter Finset MeasureTheory NonGaussian Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Green (discount discount_pos)
open Meet.Reading (positive)
open Recovery.Letter.Restart.Symmetry (Group3)
open Jet (Fields Laws Solvers input point)
open Word.Arm (Sampling)
open Real (exp)
open scoped Classical Topology
open Update.Ring (Step)
open Recovery.Letter (Word)
open WordJet (Direction)
open Meet.Taylor (table kernel)
open Recovery.Layer.Band.Tree (combine le_combine)
open Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Posterior

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {N m n k : ℕ}
    {K : Channel (width m) A} {κ r₀ : ℝ}
    {β : Group3 →* Equiv.Perm A} {hc : Meet.Mixing.Interior K} {hκ : 0 < κ}
    {D : Detector A X} {hN : D.sites ⊆ box N} {u : ∀ n, Sampling X (n+1)}
    {q : ℕ → ℕ → Letters A} {hq : ∀ s i, Lower (q s i) κ} {hh : ∀ s i, Homogeneous (q s i)}
    {l : Filter ℕ} {R S : ℕ → ℕ} {hs : ∀ s, N ≤ S s}
    {Y : Fields X q} {F : Laws A X S} {w₀ : Solvers q S X}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {η ε : ℝ}

variable (b : Jet.Series l R β hc hκ hq hh D hN hs u w₀ r₀ Y F)
    (hr : Update.Ring.Physical ν η)
    (ht : ∀ᶠ s in l, ∀ i < 2*R s, Step ν hc (q s i) (q s (i+1)) η)
    (hm : 0 < m) (he : Supported ν ε) (hη : η ≤ ε)

def rules (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ s i, Lower (q s i) κ)
    (Y : Fields X q) (F : Laws A X S) (s : ℕ) (x : X) (i : ℕ) :=
  coefficient hc (positive (hq s i) hκ) (point hκ (hq s) (Y s x) (F s x) i)

include b hr ht hm he hη in
set_option maxHeartbeats 900000 in
theorem regular : Regular l R q (rules hc hκ hq Y F) := by
  intro k r h
  obtain ⟨C,hC,e,he',h₀⟩ := he r h
  have hu := collect (fun d => node hr ht (fun s i => positive (hq s i) hκ)
    (fun s i => positive (hq s (i+1)) hκ) (by omega : 0 < 2*r) d (Z := input hκ hq Y F)
    (fun t _ => (b.stage t).tame b.built)) k
  obtain ⟨J,a,P,hJ,c,hc',hu⟩ := hu
  refine ⟨J,a,P,hJ,min c e,lt_min hc' he',fun γ hγ => ?_⟩
  obtain ⟨B,hB,hu⟩ := hu γ hγ
  refine ⟨1+B+C,by linarith,?_⟩
  filter_upwards [ht,hu] with s h₁ h₂ x hx i hi n M L hn hM h₄ hP
  exact combine_rates hc hκ (hq s) i (point hκ (hq s) (Y s x) (F s x) i)
    hB hC hγ hi hn hM hP
    (h₀ hc hκ (hq s) hM i _ hm hη (h₁ i hi) h₄) (h₂ x hx i hi)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Spatial
end
