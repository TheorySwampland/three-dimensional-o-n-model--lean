module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Pair.Balance

/-! At the two marked points a single conformal velocity gives the
balance of actual lattice insertions. The resulting form lives on the
same stationary quotient as the period detector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Pair

open Critical Reference Reference.LocalTest Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup Outer)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap average)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (residue residue_read)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing Jet RealJet realForm inducedGroup inducedSpace)
open Terminal (Column Operator Infinitesimal)
open Letter.Period.Separated (along)
open Module MvPowerSeries Finset Filter
open scoped Classical Matrix Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r} {he : Outer v}
    {z : Level s he 3} (p : Projection z)
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ) (w : Letter.Period.Neutral s)

local notation "B" => QuotientRing (Fin r) a.drift M
local notation "Table" => Matrix (EnergyIndex v 3) (EnergyIndex v 3) B

local notation "τ" => residue a.drift M a.experiment.zero

variable {n : ℕ} (hn : n ≤ M) (ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet n)

local notation "J" => Jet ℂ n


open UniqueCFT.Rigidity
open Letter.Axis (Along TwoPoint pair)

theorem two_point {t : ℝ} {e : Ward.Position} (he : e ⬝ᵥ e = 1)
    (W : Ward.Kernel (Fin 2) (Column (Fin r) n) J)
    (hW : let _ := inducedGroup J
          let _ := inducedSpace J
          Ward.Holds (Ward.Velocity.balance e)
            (LinearMap.toContinuousLinearMap (Letter.Axis.rate t (arcStep a M w ψ))) W (Ward.pairAt e))
    (h : ∀ x y, pair (arcTable p a M w ψ axisSite) x y = W (Ward.pairAt e) ![x,y]) :
    TwoPoint t (arcStep a M w ψ) (report p a M w ψ axisSite) := by
  let _ := inducedGroup J
  let _ := inducedSpace J
  refine ⟨e,W,he,hW,fun x y L => ?_⟩
  rw [← h]
  exact report_limit p a M w ψ axis_ne x y L

variable {ν : Collision.State} {S : LatticeFamily} {f : RealTest}

theorem metric
    (h : ∀ M n : ℕ, n ≤ M → ∀ ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet n,
      ∃ t : ℝ, t ≠ 0 ∧ Along t (arcStep a M w ψ) (report p a M w ψ axisSite))
    (hν : IsFreeBoundaryState NonGaussian.betaChi ν) (hS : IsRawField S)
    (hp : f ≠ 0) (hQ : Q ∈ clusterLaws ν S f) :
    ∀ M : ℕ, ∃ H : Matrix (Fin r) (Fin r) (Letter.Period.Separated.Quotient a.drift M),
      Hᵀ = H ∧ H * a.measured M w.increment = (a.measured M w.increment)ᵀ * H ∧
      H.map (Letter.Period.Separated.residue a.experiment.zero) = 1 :=
  fun M => ⟨form p a M w,form_symmetric p a M w,reciprocity p a M w (h M),
    form_origin p a M w (Plane.Vertex.joint v.system hν hS hp hQ)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Pair
end
