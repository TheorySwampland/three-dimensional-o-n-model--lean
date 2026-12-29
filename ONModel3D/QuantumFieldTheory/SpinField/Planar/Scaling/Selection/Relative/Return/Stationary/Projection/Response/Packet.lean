module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Stationary.Projection.Response

/-! The full and omitted response formulas consume the normalized
tangent columns of the actual invariant packet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period

open Reference Reference.LocalTest Reference.Action Reference.Action.Series
open Meet.Reading Meet.Reading.Orbit Meet.Reading.Orbit.Insertion
open Packet.Field Module

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A} (s : Low.Setup v r)

theorem packet_partial_potential (j : Fin r) :
    seriesPartial j s.dynamics.potential =
      linear (v.U.I v.fixed) (packetTangent s j) := by
  apply Series.ext
  intro d
  rw [seriesPartial,term_ofFn,term_linear,packetTangent,seriesPartial,term_ofFn,map_smul]
  congr 1

theorem packet_posterior_partial (j : Fin r) (f : regular v.fixed) (d : Fin r →₀ ℕ) :
    let T := s.dynamics.T s.dynamics.potential
    HasSum (fun x => (term d (covarianceSeries T v.homogeneous f x
      (linear (v.U.I v.fixed) (packetTangent s j)))).val)
      (term d (seriesPartial j (ofFn fun b => T b f))).val := by
  intro T
  rw [← packet_partial_potential s j]
  exact posterior_partial_sum v.screen v.homogeneous (.inl rfl) s.dynamics.initial
    (s.dynamics.posterior s.dynamics.potential s.dynamics.initial) j f d

theorem packet_missing_partial (i : Site)
    {T : (Fin r →₀ ℕ) → Module.End ℝ (regular v.fixed)}
    (hT : Predicts (weight_box v.estimates s.dynamics.potential s.dynamics.initial) (puncture i) T)
    (j : Fin r) (f : regular v.fixed) (d : Fin r →₀ ℕ) :
    HasSum (fun x => (term d (covarianceSeries T v.homogeneous f x
      (linear (v.U.I v.fixed) (packetTangent s j)))).val)
      (term d (seriesPartial j (ofFn fun b => T b f))).val := by
  rw [← packet_partial_potential s j]
  exact posterior_partial_sum v.screen v.homogeneous (.inr ⟨i,rfl⟩) s.dynamics.initial hT j f d

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period
end
