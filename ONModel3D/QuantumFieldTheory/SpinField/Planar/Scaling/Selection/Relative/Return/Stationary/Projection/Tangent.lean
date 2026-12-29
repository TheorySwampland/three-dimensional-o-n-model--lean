module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Stationary.Projection.Preserve

/-! Tangent columns of the actual center potential are formally
normalized by the same low readings as the original graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period

open Reference Reference.Action Reference.Action.Series MvPowerSeries
open Meet.Reading Meet.Reading.Orbit
open Packet.Field

variable {ι : Type} {E : Type*} [AddCommGroup E] [Module ℝ E]

def seriesPartial (j : ι) (w : Series ι E) : Series ι E :=
  ofFn fun d => ((d j : ℝ) + 1) • term (d + Finsupp.single j 1) w

theorem evaluate_partial (L : E →ₗ[ℝ] ℝ) (w : Series ι E) (j : ι) :
    evaluate L (seriesPartial j w) = pderiv j (evaluate L w) := by
  ext d
  rw [evaluate_coeff,coeff_pderiv,evaluate_coeff,seriesPartial,term_ofFn,map_smul,smul_eq_mul,mul_comm]

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    (s : Low.Setup v r)

def packetTangent (j : Fin r) : Series (Fin r) ↥(v.U.Sym v.fixed) :=
  seriesPartial j s.dynamics.W

theorem packetTangent_read (i j : Fin r) :
    evaluate (s.reading i).column (packetTangent s j) = if i = j then 1 else 0 := by
  have hn : evaluate (s.reading i).column s.dynamics.W = X i := s.dynamics.graph.normal i
  rw [packetTangent,evaluate_partial,hn]
  by_cases h : i = j
  · subst j
    rw [pderiv_X_self,ite_eq_left rfl]
  rw [pderiv_X_of_ne h,ite_eq_right h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period
end
