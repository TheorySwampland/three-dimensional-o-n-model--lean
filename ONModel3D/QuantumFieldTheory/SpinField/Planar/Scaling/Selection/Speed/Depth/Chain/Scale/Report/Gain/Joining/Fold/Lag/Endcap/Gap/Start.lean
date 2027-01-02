module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Gap.Context
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Use one annular prediction to move an arbitrary bundle of reports onto the geometric chain. The prediction price uses the small output bound separately from the original uniform bound. -/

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

set_option maxHeartbeats 1800000 in
theorem Context.start (u : Placed m N j d p) (ht : 1 ≤ t)
    (hR : Entry.Bundle K j (j*Entry.cost N j) ↑(TreeJet.Layout.inner m (j^N) d p) R)
    (g : Prediction Q k r ↑(TreeJet.Layout.inner m (j^N) d p) R X f B E)
    (hf : ∀ i, testNorm k r (f i) ≤ W) :
    Offset Q (u.sample hc) P (center 0 L p) (width L*d) k r (t:ℝ)⁻¹
      ↑(TreeJet.Layout.outer m (j^N) d p) X (3*B) (E+η*B) (3*W) := by
  have hp := u.passage hc le_rfl a.passage hR
  have hv := (g.mono (coe_subset.mpr Relay.Layout.nested) le_rfl le_rfl).advance
    hp (by norm_num) le_rfl a.nonneg
  have hr := a.positive
  have hu := inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr ht : (1:ℝ) ≤ t)
  refine ⟨0,Q.predict (u.sample hc) R k r (1/2) f,?_,?_⟩
  · change Prediction _ _ _ _ _ (X - 0) _ _ _
    rw [sub_zero]
    exact hv
  refine Scalar.Charge.mean_bound _ fun o => ?_
  exact (Exchange.reduce (by positivity) (mul_le_of_le_one_left hr hu) _ _).trans
    (Q.predict_bound _ _ (by norm_num) le_rfl _ hf o (hp.positive o))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap.Gap
end
