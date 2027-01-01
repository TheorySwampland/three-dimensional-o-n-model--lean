module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Reprice.Width
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Reprice.Transfer

/-! A single real printed functional and its dilation law suffice
for the weak and strong inputs. The stamp retains the same coordinates
and dual on every larger slice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Reprice

open Critical Network Network.Flow Filter
open Network.Eliminate (low)
open Equator.Rigid (normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Mobius.Table (Kit diagram)
open Network.Diagram (Graph)

namespace Transport

variable {Q : FieldLaw 2} {Δ p d u : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {F : Frame κ} {η μ θ : Wide} {N : Tuning κ} {k : Kit κ}
    {f : (κ → ℝ) →L[ℝ] space Q Δ} {g : space Q Δ →L[ℝ] κ → ℝ}
    {D : (κ → ℝ) →L[ℝ] κ → ℝ}
    {z : Realization F N (normalizedKernel Q) Δ k f g D}
    {bound : Network.Diagram.Weight.Bound F.cost (fun ω : Graph F.protect F.ratio.val =>
      diagram (normalizedKernel Q) Δ k F.ratio.val ω.2.val)}
    {t : Network.Flow.Grade.Gain F (baseline F.period z.sound F.cost_pos bound)}
    {X : Supply κ Q Δ p d u η} (J : Transport z bound t X)
    {V : Flow.Family → ℝ}

local notation "O" => baseline F.period z.sound F.cost_pos bound

set_option maxHeartbeats 800000

open Mark (Book Space moment)

variable {b : Book κ} {L : Space ℝ →ₗ[ℝ] ℝ} {U : Module.End ℝ (κ → ℝ)}
    {r : ℝ} {x : Table.Map F.Tone}

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem actual_widen {o : F.Tables} (a : Grade.Gain F o) (hv : Steady F.cost F.period_pos o V)
    (hw : μ.val ≤ θ.val) (x : Table.Map F.Tone) :
    a.actual θ (F.widen μ.val θ.val x) = a.actual μ x := by
  rw [Grade.Gain.actual,Grade.Gain.actual,a.down_widen hw,← F.value_put hv μ θ hw]

def stampAt (hv : Steady F.cost F.period_pos O V) (hμ : μ.val ≤ 1/10)
    (he : F.ends = b.ends) (hd : ∀ y, Mark.gram F L (U y) = y)
    (hc : Mark.Dilates (moment L) F.ratio r) (hp : b.Printed L U F (t.actual μ x)) :
    Interpret.Stamp (X.atWidth μ hμ).h X.m.a X.o (J.move x) :=
  (J.atWidth hv μ hμ).stamp he hd hc hp

def stampWiden (hv : Steady F.cost F.period_pos O V) (hw : μ.val ≤ θ.val)
    (hθ : θ.val ≤ 1/10) (he : F.ends = b.ends) (hd : ∀ y, Mark.gram F L (U y) = y)
    (hc : Mark.Dilates (moment L) F.ratio r) (hp : b.Printed L U F (t.actual μ x)) :
    Interpret.Stamp (X.atWidth θ hθ).h X.m.a X.o
      (X.F.widen μ.val θ.val (J.move x)) := by
  rw [← J.move_widen hv hw]
  refine J.stampAt hv hθ he hd hc ?_
  rw [actual_widen t hv hw]
  exact hp

end Transport

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Reprice
end
