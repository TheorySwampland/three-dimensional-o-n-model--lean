module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Pair.Reciprocal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Insert

/-! A single visit threshold gives both reciprocity and the period tests for
the physical magnetic response, uniformly in the choice of stationary coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Pair

open Critical NonGaussian Reference Meet.Restart
open Letter Letter.Packet.Field Letter.Period
open Speed.Depth.Radial.Magnetic
open Equator.Law (dimension)
open scoped Classical Matrix

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest}

theorem physical_trials (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hw : Equator.Rigid.Measured ν S p) :
    ∃ δ > (0:ℝ), ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
      [Nonempty A] {Q : FieldLaw 2} {m r : ℕ} {v : Model Q (dimension p Q) m A}
      (s : Low.Setup v r), Q ∈ clusterLaws ν S p → Tagged.Visits ν δ v.interior v.q →
      Low.Inner v → ∀ (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
        (Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F) (w : Neutral s),
      (∀ M : ℕ, ∃ H : Matrix (Fin r) (Fin r) (Separated.Quotient a.drift M), Hᵀ = H ∧
        H * a.measured M w.increment = (a.measured M w.increment)ᵀ * H ∧
        H.map (Separated.residue a.experiment.zero) = 1) ∧
      ∀ M : ℕ, Nonempty (Period.Test a.drift (Insert.mark s a (Insert.response s w) w.increment)
        a.experiment.zero (1 : Matrix (Fin r) (Fin r) ℝ) M) := by
  obtain ⟨δ,hδ,h⟩ := Smooth.physical hν hS hp hw
  refine ⟨δ,hδ,?_⟩
  intro A _ _ _ _ Q m r v s hQ hv hi a w
  have ha := h s hQ hv hi
  obtain ⟨V⟩ := ha.2 3 le_rfl
  have he := V.outside.low V.cutoff
  have hG := reciprocal hν hS hp hQ hi he ha a w
  exact ⟨hG,Insert.trials s a w hν hS hp hQ he hG⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Pair
end
