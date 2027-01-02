module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Gap.Start
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Gap.Budget
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Iterate the prediction on k plus one concentric gaps, charging the uniform part of the error separately on every step. -/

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

variable {X : (↥(domain m j) → A) → Direction}
    (a : Context ν hc P Q N n₀ k r η M D)
include a

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4096 in
theorem Context.iterate (u : Placed m N j d p) (ht : 1 ≤ t) (hd : n₀ ≤ d)
    (hB : 0 ≤ B) (hW : 0 ≤ W)
    (g : Offset Q (u.sample hc) P (center 0 L p) (width L*d) k r (t:ℝ)⁻¹
      ↑(TreeJet.Layout.outer m (j^N) d p) X B E W)
    (i : ℕ) (v : Placed m N j (level d t i) p) :
    Offset Q (v.sample hc) P (center 0 L p) (width L*level d t i) k r (t:ℝ)⁻¹
      ↑(TreeJet.Layout.outer m (j^N) (level d t i) p) X
      (budget M D k^i*B) (E+η*(budget M D k^i*B))
      (budget M D k^i*((t:ℝ)⁻¹^i*W + η*B)) := by
  have hη := a.nonneg
  induction i with
  | zero =>
    simp only [level,pow_zero,one_mul]
    exact g.mono le_rfl (le_add_of_nonneg_right (mul_nonneg hη hB))
      (le_add_of_nonneg_right (mul_nonneg hη hB))
  | succ i ih =>
    have h := placed ht u v.bound (Nat.le_succ i)
    have hp := h.transition v hc (distinct ht d i) le_rfl a.passage
    have hr := a.region ht hd h v
    have hx := advance hr (coe_subset.mpr ((h.hidden v (distinct ht d i)).trans
      Relay.Layout.nested)) hp a.positive (by norm_num) le_rfl hη (ih h)
    obtain ⟨h₁,h₂⟩ := allowance a.forward.1 a.factor k i hB hη E
    exact hx.mono h₁ h₂ (fee a.forward.1 a.factor k i hB hη hW hr.lower hr.upper)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap.Gap
end
