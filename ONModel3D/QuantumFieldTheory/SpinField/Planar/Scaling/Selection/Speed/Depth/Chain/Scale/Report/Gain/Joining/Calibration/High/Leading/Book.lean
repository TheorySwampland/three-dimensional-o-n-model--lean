module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Leading.Arc
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Reprice.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Spin

/-! A physical printed sample gives a single marked stamp and all
colour symmetries of its real law. No conversion through finite jets
is used at a nonzero point of the arc. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High

open Network Network.Flow Filter
open Network.Eliminate (low)
open Critical.Interaction (Kernel OrthogonalLaw)
open Spherical (Data)
open Network.Flow.Grade (law law_similar law_center law_agrees law_dilates law_keeps law_balanced)

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q μ : FieldLaw 2} {Δ p d u δ : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    {η : Wide} {X : Supply κ Q Δ p d u η} {K : Kernel 2}

theorem Supply.RealLaw.of_law {v : Table.Map X.F.Tone}
    {t : Interpret.Stamp X.h X.m.a X.o v} (s : Spherical.Data μ K δ) (ho : OrthogonalLaw μ)
    (hb : Mark.Orbit.Invariant t.b ℝ) (hl : t.L = Network.Flow.Grade.law K δ) : X.RealLaw K δ t := by
  refine ⟨?_,?_,hb,?_,?_,?_,?_⟩
  · rw [hl]; exact law_agrees K δ
  · rw [hl]; exact law_similar s.conformal
  · rw [hl]; exact law_keeps s ho
  · rw [hl]; exact law_balanced s ho
  · rw [hl]; exact law_center K δ _
  · rw [hl,← Real.rpow_neg X.F.ratio.property.le]
    exact law_dilates s.conformal _

namespace Reprice.Transport

open Equator.Rigid (normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Mobius.Table (Kit diagram)
open Diagram (Graph)

variable {F : Frame κ} {N : Tuning κ} {k : Kit κ}
    {f : (κ → ℝ) →L[ℝ] space Q Δ} {g : space Q Δ →L[ℝ] κ → ℝ}
    {D : (κ → ℝ) →L[ℝ] κ → ℝ}
    {z : Realization F N (normalizedKernel Q) Δ k f g D}
    {bound : Diagram.Weight.Bound F.cost (fun ω : Graph F.protect F.ratio.val =>
      diagram (normalizedKernel Q) Δ k F.ratio.val ω.2.val)}
    {t : Network.Flow.Grade.Gain F (baseline F.period z.sound F.cost_pos bound)}
    (J : Transport z bound t X)

theorem stamp_law {b : Mark.Book κ} {U : Module.End ℝ (κ → ℝ)} {x : Table.Map F.Tone}
    (s : Spherical.Data μ K δ) (ho : OrthogonalLaw μ) (hb : Mark.Orbit.Invariant b ℝ)
    (he : F.ends = b.ends) (hd : ∀ y, Mark.gram F (Network.Flow.Grade.law K δ) (U y) = y)
    (hp : b.Printed (Network.Flow.Grade.law K δ) U F (t.actual η x)) :
    ∃ w : Interpret.Stamp X.h X.m.a X.o (J.move x), w.b = b ∧ w.L = Network.Flow.Grade.law K δ ∧
      w.D = U ∧ X.RealLaw K δ w := by
  let w := J.stamp he hd (law_dilates s.conformal F.ratio) hp
  exact ⟨w,rfl,rfl,rfl,Supply.RealLaw.of_law s ho hb rfl⟩

end Reprice.Transport
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High
end
