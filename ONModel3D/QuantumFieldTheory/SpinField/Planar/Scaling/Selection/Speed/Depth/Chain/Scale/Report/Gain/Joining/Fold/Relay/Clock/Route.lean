module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Clock.Tolerance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Clock.Allowance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Relative.Path
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Build the measured route from a common physical sensor and the reserved constants on its original cylinder. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Clock

open Critical Filter Finset MeasureTheory NonGaussian Reference WordJet Network
open Stress.Fixed.Construction.Mesh.Root.Block (width center)
open Recovery.Letter (Sensor)
open Recovery.Letter.Restart (Repeated)
open Network.Eliminate (low)
open Network.Flow.Mark (Book)
open TreeJet (Kernel Model Measured Residual Transferable StableLaw)
open Relay.Layout (Context Readout wall precision)
open Relay.Relative (Certificate Resolution Accuracy)
open Real (exp)
open scoped Classical Topology Matrix

set_option maxRecDepth 4096
set_option maxHeartbeats 1900000

variable {A κ : Type} [Fintype A] [Fintype κ]
    {m N j B n i L n₀ D l k : ℕ} {p : Site} {R ρ r : Spacing} {K : Channel (width m) A}
    {Λ : FieldLaw 2} {Δ w : ℝ} [FiniteDimensional ℝ (low Λ Δ w)]
    {e : OrthonormalBasis κ ℝ (low Λ Δ w)} {θ A₀ C b₀ ε G Z D₀ M σ : ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {F : Flow.Frame κ} {b : Book κ} {h : Context K N j B n p R ρ F b ε r}
    {P : Sensor A 0 L} {Q : Model (↥(Layout.domain m j) → A)}
    {g : ℕ → Readout A ℝ m N j ρ}

local notation "x₀" => center 0 L p
local notation "X₀" => Short.inner hν R b.unit b.base b.left
local notation "Z₀" => Short.outer hν R b.unit b.base b.right

variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {a : Fund ν b D₀ A₀ C b₀ B} {t : Budget a.u k l M σ}
    {η : ℝ}

theorem build (hC : 0 ≤ C) (hz : 1 ≤ Z) (hh : Z ≤ D₀)
    (hj : 1 ≤ j) (ha : OnTime a t G Z η j)
    (hm : Measured P ν Q) (hr : Repeated L P.read)
    (hq : Restore.Passive h.interior P j θ) (hw : Resolution ν j N n₀ θ)
    (hn : n₀ ≤ wall L B R r 0) (hd : TreeJet.Layout.budget m N ≤ D)
    (h₁ : Transferable K D j k (Arm.test σ k j) a.u.δ (exp (-t.c*j)) Q)
    (h₂ : Transferable K D j k (Arm.test σ k j) a.u.γ (exp (-t.c*j)) Q)
    (hs : StableLaw K D j k (Arm.test σ k j) (precision a.u) (exp (-t.c*j)) Q)
    (he : ∀ i < n, Height.Effective e ν A₀ C b₀ B (wall L B R r i)
      (X₀ (wall L B R r i)) (Z₀ (wall L B R r i)))
    (hg : ∀ i (hi : i ≤ n), Restore.Resolved hν h hi P (g i) Z a.η) :
    Certificate (t.fee (Arm.test σ k j) j hj) hν h P Q (fun i => Compare.lift (g i)) g e
      D n₀ θ A₀ C b₀ a.δ := by
  let d := t.fee (Arm.test σ k j) j hj
  obtain ⟨hc,hc',ht,_,_,_⟩ := ha.2 hj (Arm.test σ k j)
  refine ⟨hm,hr,hq,hw,hn,hc,hd,hc',h₁,h₂,hs,?_,rfl,rfl,hC,a.slack,ht,he,?_⟩
  · intro i hi
    exact (Compare.constant (d := d) (p := p) (r := Layout.level F.ratio r i) (g := g i)
      fun x _ c o => ((hg i hi.le).cap (Layout.mark p b.unit (Layout.level F.ratio r i)
        x c) o).trans hh).1
  exact fun i hi => a.accuracy hz hh (hg i hi.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Clock
end
