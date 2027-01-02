module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Reprice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Raw.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Sensor

/-! Carry a bounded raw table into the local frame and recover its actual magnetic exponent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Raw

open Network Network.Flow
open Network.Eliminate (low)
open Calibration.High (Supply)
open Calibration.High
open Critical
open Filter
open scoped Classical Topology Ring

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u : ℝ} {η θ : Wide} [FiniteDimensional ℝ (low Q Δ p)]
    {F : Frame κ} {o : F.Tables} {l : Grade.Gain F o} {book : Mark.Book κ}
    {C A : ℝ} {X : Supply κ Q Δ p d u η}
    {t : Grade.Raw l book θ C A Δ} {v : Table.Map X.F.Tone}

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

open Equator.Rigid (normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Mobius.Table (Kit diagram)
open Calibration.High.Reprice (Transport)

variable {N : Tuning κ} {k : Kit κ}
    {f : (κ → ℝ) →L[ℝ] space Q Δ} {g : space Q Δ →L[ℝ] κ → ℝ}
    {D : (κ → ℝ) →L[ℝ] κ → ℝ}
    {z : Realization F N (normalizedKernel Q) Δ k f g D}
    {bound : Network.Diagram.Weight.Bound F.cost (fun ω : Network.Diagram.Graph F.protect F.ratio.val =>
      diagram (normalizedKernel Q) Δ k F.ratio.val ω.2.val)}
    {V : Flow.Family → ℝ}

local notation "O" => baseline F.period z.sound F.cost_pos bound

theorem transport {a : Grade.Gain F O} (J : Transport z bound a X)
    (hv : Steady F.cost F.period_pos O V) (hw : θ.val ≤ η.val)
    (he : F.ends = book.ends) (t : Grade.Raw a book θ C A Δ) :
    Record X t (X.F.widen θ.val η.val (J.move t.x)) := by
  refine ⟨J.period,J.long,J.protect.symm,J.ends.symm,he,J.price,?_⟩
  rw [← J.move_widen hv hw]
  have hr := J.read (F.widen θ.val η.val t.x)
  change _ = Calibration.High.weight a.a (a.actual η (F.widen θ.val η.val t.x)) at hr
  rwa [Transport.actual_widen a hv hw] at hr

open Critical.Interaction (UnitTwoPoint)

theorem Record.dimension (X : Supply κ Q Δ p d u η) :
    ∀ᶠ v in 𝓝 X.base, ∀ (t : Grade.Raw l book θ C A Δ),
      Record X t v → UnitTwoPoint t.K t.δ → Slot.dimension X.o η v = t.δ := by
  filter_upwards [Leading.sensor X] with v hv t r ht
  exact (hv r.stamp (Grade.law_agrees t.K t.δ)
    (Grade.Raw.symmetric t.exchangeable) ht).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Raw
end
