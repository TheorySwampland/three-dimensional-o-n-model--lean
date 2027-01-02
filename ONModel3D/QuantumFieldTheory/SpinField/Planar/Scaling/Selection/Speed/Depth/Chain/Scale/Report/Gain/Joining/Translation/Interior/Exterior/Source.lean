module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior.Kelvin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Conformal.Active

/-! Apply the inversion estimate to the genuine volume insertion on the stationary arc. The zero-letter template has identically zero source. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior

open Selection.Letter.Period.Magnetic Selection.Letter.Period.Magnetic.Insertion
open Selection.Return.Local Selection.Return.Local.Response
open Letter.Period.Magnetic.Axis Letter.Period.Magnetic.Axis.Mixed
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup Outer)
open Letter.Period (StationaryCoordinates)
open Letter.Period.Magnetic.Short (Cloud locations)
open Letter.Period.Magnetic.Short.Free (Fields)
open UniqueCFT.Rigidity.Arc (QuotientRing Jet RealJet)
open QFTInfra.Foundation (Point)
open Acceleration.Start.Conformal (active active_rule active_continuous prepend jetContinuousMul)
open scoped Classical Topology

attribute [local instance] jetGroup jetSpace jetComplete jetContinuousMul

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r n q M : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    {a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F}
    {he : Outer v} {z : Level s he 3} (p : Projection z) (w : Letter.Period.Neutral s)
    {α : ℝ} (U : Fields a α) {ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet (n+1)}
    {u : Fin r → Jet ℂ n} (hu : Moves a M w ψ u) (hc : U.seed.Cubic)
    (hl : Laws p w U.spectrum U.seed U.ratio (Selection.Return.Local.Response.lower a M ψ))

set_option maxHeartbeats 1700000
set_option maxRecDepth 4096

include hu hc hl

theorem source_decay (k : Fin q → Fin 2) (x : Cloud q) (hx : Function.Injective x)
    (μ : Module.Dual ℝ (Jet ℂ n)) :
    ∃ R C : ℝ, 1 ≤ R ∧ 0 ≤ C ∧ ∀ y : Point 2, R ≤ QFTInfra.Foundation.radius y →
      |μ (active p w U ψ u k x y)| ≤ C * (QFTInfra.Foundation.radius y)⁻¹ ^ 6 := by
  cases q with
  | zero =>
    refine ⟨1,0,le_rfl,le_rfl,fun y _ => ?_⟩
    rw [active,vacant_any p w U hu,map_zero,abs_zero,zero_mul]
  | succ q =>
    obtain ⟨R,C,hR,hC,h⟩ := kelvin (active_rule p w U hu hc hl k)
      (active_continuous p w U ψ u k) hx μ μ.toContinuousLinearMap.continuous
    refine ⟨R,C,hR,hC,fun y hy => ?_⟩
    simpa only [prepend,Fin.cons_zero,Fin.cons_succ] using h y hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior
end
