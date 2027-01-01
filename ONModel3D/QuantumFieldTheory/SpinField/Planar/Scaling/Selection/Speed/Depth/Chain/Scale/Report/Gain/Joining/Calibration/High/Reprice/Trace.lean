module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Reprice.Width
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Datum

/-! A scalar trace sees the same mark price as pointwise evaluation.
Its bounded inverse recovers every original word, including empty words. -/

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

variable {ι R : Type} [Fintype ι] [CommRing R] [Algebra ℝ R]
    (φ : Mark.Trace ι R) {y : (ι → ℝ) → Table.Map F.Tone}

theorem diagram_price (hv : Steady F.cost F.period_pos O V)
    (μ : Wide) (hy : AnalyticAt ℝ y 0) (w : Flow.Family) :
    φ.diagram X.o μ (J.move ∘ y) w =
      t.a^count w.2 • φ.diagram O μ (t.down ∘ y) w := by
  have he : Mark.datum X.o μ (J.move ∘ y) w = fun s =>
      t.a^count w.2 * Mark.datum O μ (t.down ∘ y) w s :=
    funext fun s => congrFun (J.readAt hv μ (y s)) w
  have ha := Mark.datum_analytic O μ ((t.down.analyticAt _).comp hy) w
  rw [Mark.Trace.diagram,he,φ.const_mul _ ha,Algebra.smul_def]
  rfl

theorem diagram_recovered (hv : Steady F.cost F.period_pos O V)
    (μ : Wide) (hy : AnalyticAt ℝ y 0) (w : Flow.Family) :
    (t.a⁻¹)^count w.2 • φ.diagram X.o μ (J.move ∘ y) w =
      φ.diagram O μ (t.down ∘ y) w := by
  rw [J.diagram_price φ hv μ hy,inv_pow,smul_smul,
    inv_mul_cancel₀ (pow_ne_zero _ (one_pos.trans_le t.one).ne'),one_smul]

end Transport

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Reprice
end
