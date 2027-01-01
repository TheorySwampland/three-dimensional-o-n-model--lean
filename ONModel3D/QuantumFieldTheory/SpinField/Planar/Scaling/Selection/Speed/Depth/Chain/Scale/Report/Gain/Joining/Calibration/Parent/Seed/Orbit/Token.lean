module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Raw.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit.Reading

/-! Keep the printed series and inverse Gram map together with the same stamp on the separated kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit

open Filter Network Network.Flow Acceleration
open Network.Eliminate (low Label)
open High (Supply)
open High.Reprice (Transport)
open Letter.Packet.Field.Annulus.Symmetry (sector fixedEigen)
open Critical
open scoped Classical Topology

variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {Q : FieldLaw 2} {Δ p P d u : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    [FiniteDimensional ℝ (low Q Δ P)] {sp : Flow.Spectrum Q Δ} {r : ℕ}
    {e : OrthonormalBasis κ ℝ (low Q Δ P)}
    {q : OrthonormalBasis ι ℝ (sector sp.system sp.orthogonal P)}
    {y : OrthonormalBasis (Fin r) ℝ (fixedEigen sp.system sp.orthogonal 3)}
    {r₀ r₁ L price : ℝ} {β l : ℕ} {c₀ : κ → Label r₀ r₁ →₀ ℝ}
    {d₀ : κ → Mobius.Table.Outside →₀ ℝ}
    (t : Grade.Template sp e q y r₀ r₁ L β l c₀ d₀ price)
    {η μ θ : Wide} {X : Supply κ Q Δ p d u η}
    (J : Transport t.result.valid t.result.bound t.gain X)

set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open Critical.Interaction (OrthogonalLaw Kernel)
open High.Interpret (Stamp)
open Spherical.Moment (Exchangeable)

variable {b : Table.Map X.F.Tone} {x : Table.Map t.frame.Tone}
    {K : Kernel 2} {δ : ℝ}

structure Token (X : Supply κ Q Δ p d u η) (b : Table.Map X.F.Tone)
    (x : Table.Map t.frame.Tone) (K : Kernel 2) (δ : ℝ) where
  stamp : Stamp X.h X.m.a X.o b
  exchangeable : Exchangeable K
  conformal : Critical.Interaction.Conformal K δ
  continuous : ∀ n c, ContinuousOn (K n c) {z | Function.Injective z}
  book : stamp.b = t.book
  kernel : stamp.L = Grade.law K δ
  dual : ∀ z, Mark.gram t.frame (Grade.law K δ) (stamp.D z) = z
  printed : t.book.Printed (Grade.law K δ) stamp.D t.frame (t.gain.actual η x)

variable {t} in
theorem Token.similar (e₀ : Token t X b x K δ) : Mark.Similar e₀.stamp.L := by
  rw [e₀.kernel]
  exact Grade.Raw.law_similar e₀.exchangeable e₀.conformal

theorem token (he : Exchangeable K) (hc : Critical.Interaction.Conformal K δ)
    (hu : ∀ n c, ContinuousOn (K n c) {z | Function.Injective z})
    (U : Module.End ℝ (κ → ℝ)) (hU : ∀ z, Mark.gram t.frame (Grade.law K δ) (U z) = z)
    (hp : t.book.Printed (Grade.law K δ) U t.frame (t.gain.actual η x)) :
    Nonempty (Token t X (J.move x) x K δ) := by
  let T := J.stamp t.book_ends hU (Grade.Raw.law_dilates he hc t.frame.ratio) hp
  exact ⟨⟨T,he,hc,hu,rfl,rfl,hU,hp⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit
end
