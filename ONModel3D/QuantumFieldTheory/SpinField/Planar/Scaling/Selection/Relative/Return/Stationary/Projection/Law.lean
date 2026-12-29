module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Stationary.Projection.Law.Euler
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Stationary.Projection.Law.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Mark.Shift.Packet

/-! The letter law changes along a genuine stationary arc by the
full-lattice covariance response to the transported neutral columns. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period

open Critical NonGaussian Reference Reference.LocalTest Reference.Action Reference.Action.Series
open Packet.Field Module MvPowerSeries Measured
open UniqueCFT.Rigidity.Arc (QuotientRing RealJet)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A} (s : Low.Setup v r)
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    {M n : ℕ} (hn : n ≤ M) (ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet n)

theorem packet_law_euler (z : Fin r → Series (Fin r) ↥(v.U.Sym v.fixed))
    (hz : ∀ i (L : Dual ℝ (regular v.fixed)),
      a.eval M (evaluate (L.comp (packetGradient (v := v) 0)) (z i)) =
        a.eval M (evaluate (L.comp (packetGradient (v := v) 0)) (packetTangent s i)))
    (f : regular v.fixed) :
    euler n (a.arcRead ψ (Center.reading s.dynamics.Q (embed f))) =
      ∑ i, a.arcVelocity hn ψ i * a.arcRead ψ (Center.reading s.dynamics.Q
        (packetResponse s (z i) (packetGreen s f))) := by
  rw [packet_euler_transfer s a hn ψ f]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  exact congrArg (fun u => (ψ u).val) (packetResponse_read s a M i (z i) (hz i) (packetGreen s f)).symm

theorem Neutral.law_euler (w : Neutral s)
    {ν : Collision.State} {S : LatticeFamily} {p : RealTest}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (he : Low.Outer v)
    (f : regular v.fixed) :
    euler n (a.arcRead ψ (Center.reading s.dynamics.Q (embed f))) =
      ∑ i, a.arcVelocity hn ψ i * a.arcRead ψ (Center.reading s.dynamics.Q
        (packetResponse s (w.column i) (packetGreen s f))) :=
  packet_law_euler s a hn ψ w.column
    (fun i L => ((w.identify a M hν hS hp hQ he
      (fun j g => packet_stationary_tangent s a M j 0 g)).1 i L).symm) f

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period
end
