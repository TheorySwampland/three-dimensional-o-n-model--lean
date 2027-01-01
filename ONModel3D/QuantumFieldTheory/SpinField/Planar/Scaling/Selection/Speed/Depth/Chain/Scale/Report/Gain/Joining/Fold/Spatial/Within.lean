module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Spatial.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Spatial.Subinterval
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! On a centered interval the discount is exactly the discount at the relative index.
All radii and constants thus work simultaneously for every shorter time. -/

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

include b hr ht hm he hη in
set_option maxHeartbeats 900000 in
theorem within : Regular (comap sample l) (span R)
    (fun v i => q (sample v) (start R v + i))
    (fun v x i => rules hc hκ hq Y F (sample v) x (start R v + i)) := by
  intro k r h
  obtain ⟨C,hC,e,he',h₀⟩ := he r h
  have hu := collect (fun d => node hr ht (fun s i => positive (hq s i) hκ)
    (fun s i => positive (hq s (i+1)) hκ) (by omega : 0 < 2*r) d (Z := input hκ hq Y F)
    (fun t _ => (b.stage t).tame b.built)) k
  obtain ⟨J,a,P,hJ,c,hc',hu⟩ := hu
  refine ⟨J,a,P,hJ,min c e,lt_min hc' he',fun γ hγ => ?_⟩
  obtain ⟨B,hB,hu⟩ := hu γ hγ
  refine ⟨1+B+C,by linarith,?_⟩

  have hsample : Tendsto sample (comap sample l) l := tendsto_comap
  filter_upwards [hsample.eventually ht,hsample.eventually hu] with v h₁ h₂ x hx i hi n M L hn hM h₄ hP
  let s := sample v
  let j := start R v + i
  obtain ⟨hj,hd⟩ := offset hi
  have h' := h₂ x hx j hj
  change ((j:ℤ)-R s) = _ at hd
  change ∀ d ≤ k, Paid (q s j) (q s (j+1)) (2*r) J a P c
    (B*discount γ ((j:ℤ)-R s)) (rules hc hκ hq Y F s x j d) at h'
  rw [hd] at h'
  exact combine_rates (q := fun i => q s (start R v + i)) hc hκ (fun i => hq s (start R v + i)) i
    (point hκ (hq s) (Y s x) (F s x) j)
    hB hC hγ hi hn hM hP
    (h₀ hc hκ (hq s) hM j _ hm hη (h₁ j hj) h₄) h'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Spatial
end
