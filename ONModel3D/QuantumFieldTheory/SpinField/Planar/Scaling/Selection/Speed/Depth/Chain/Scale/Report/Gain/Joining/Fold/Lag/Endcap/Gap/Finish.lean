module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Gap.Iterate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Gap.Recovery
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! After k plus one gaps the k-th order cost of restoring the test radius leaves one complete reciprocal factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap.Gap

open Critical MeasureTheory NonGaussian Filter Finset Real WordJet TreeJet
open Reference (Channel)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos center)
open Recovery.Letter (Sensor)
open Recovery.Letter.Restart (Repeated)
open Relay.Layout (Placed domain)
open scoped Classical Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {m N L j d t k i n₀ : ℕ} {p : Site}
    {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {K : Channel (width m) A} {hc : Meet.Mixing.Interior K} {P : Sensor A 0 L}
    {Q : Model (↥(domain m j) → A)} {r η M D E B W : ℝ}

variable {X : (↥(domain m j) → A) → Direction} {I : Type} [Fintype I]
    {R : Kernel (↥(domain m j) → A) I} {f : I → Direction}
    (a : Context ν hc P Q N n₀ k r η M D)
include a

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 4096 in
theorem Context.finish (u : Placed m N j d p)
    (v : Placed m N j (level d t (k+1)) p)
    (ht : 1 ≤ t) (hd : n₀ ≤ d) (hW : 0 ≤ W)
    (hR : Entry.Bundle K j (j*Entry.cost N j) ↑(TreeJet.Layout.inner m (j^N) d p) R)
    (g : Prediction Q k r ↑(TreeJet.Layout.inner m (j^N) d p) R X f B E)
    (hf : ∀ o, testNorm k r (f o) ≤ W)
    (hs : η*(3*B) ≤ (t:ℝ)⁻¹^k * (t:ℝ)⁻¹) :
    let H := budget M D k^(k+1)
    let b := width L*level d t (k+1)
    ∃ u₀ : Direction, ∃ w,
      Prediction Q k r ↑(TreeJet.Layout.outer m (j^N) (level d t (k+1)) p) (v.sample hc)
        (X - fun _ => u₀) w (H*(3*B)) (E+η*B + η*(H*(3*B))) ∧
      ((v.sample hc).reference P (center 0 L p) b b).mass k r w ≤
        H*((t:ℝ)⁻¹*(3*W)+(t:ℝ)⁻¹) := by
  have hB := g.link.left.nonneg
  have hm := a.start u ht hR g hf
  obtain ⟨u₀,w,hw,hc'⟩ :=
    a.iterate u ht hd (by positivity) (by positivity) hm (k+1) v
  have hb : 0 ≤ budget M D k :=
    le_trans (by norm_num : (0:ℝ) ≤ 6) (budget_base a.forward.1 a.factor k)
  exact ⟨u₀,w,hw,recover_mass (by positivity)
    (inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr ht)) hb hs hc'⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap.Gap
end
