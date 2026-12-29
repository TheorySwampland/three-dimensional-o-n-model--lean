module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Stationary.Projection.Law

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Insert

open Critical NonGaussian Reference Reference.LocalTest Reference.Action Reference.Action.Series
open Letter Letter.Period Letter.Packet.Field Module MvPowerSeries Measured
open Meet.Restart.Layer (unitTest)
open UniqueCFT.Rigidity.Arc (Jet QuotientRing RealJet)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (read)
open scoped Classical Matrix

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A} (s : Low.Setup v r)
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)

/-- Formal tests may change with the parameters of the center packet. -/
abbrev Row (v : Model Q Δ m A) (r : ℕ) := Series (Fin r) (regular v.fixed)

def event (v : Model Q Δ m A) (r : ℕ) (z : Letter.Pattern A) : Row v r :=
  embed ((label (hk := v.fixed)).mark z.1 z.2 (unitTest v.estimates))

def coordinate (i : Fin r) : Row v r :=
  (∑ y, algebraMap ℝ (MvPowerSeries (Fin r) ℝ)
    (s.orthonormalBasis.toBasis.repr (a.detector.test y) i) •
      event v r ⟨a.detector.sites,y⟩) -
  (C (a.offset i) : MvPowerSeries (Fin r) ℝ) • (embed (unitTest v.estimates) : Row v r)

def expectation := Center.reading s.dynamics.Q

def reading (x : Row v r) : MvPowerSeries (Fin r) ℝ :=
  subst a.inverse (expectation s x)

theorem event_read (z : Letter.Pattern A) :
    reading s a (event v r z) = subst a.inverse (Center.Test.words v.estimates s.dynamics.Q z) :=
  rfl

theorem coordinate_read (i : Fin r) : reading s a (coordinate s a i) = X i := by
  refine Eq.trans (congrArg (subst a.inverse) ?_) (a.left i)
  rw [coordinate,map_sub,map_sum,map_smul,expectation,s.dynamics.law.normalized,
    smul_eq_mul,mul_one,column_apply]
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [map_smul,smul_eq_mul,mul_comm]
  rfl

def specialize (M : ℕ) : MvPowerSeries (Fin r) ℝ →ₐ[ℝ] Separated.Quotient a.drift M :=
  (Separated.project a.drift M).comp (a.eval M)

theorem specialize_read (M : ℕ) (x : Row v r) :
    specialize s a M (expectation s x) =
      Separated.project a.drift M (read a.drift M (reading s a x)) := by
  rw [specialize,AlgHom.comp_apply,StationaryCoordinates.eval,atRoot_apply,reading]

theorem coordinate_specialize (M : ℕ) (i : Fin r) :
    specialize s a M (expectation s (coordinate s a i)) =
      Separated.project a.drift M (read a.drift M (X i)) := by
  rw [specialize_read,coordinate_read]

theorem arc_read {M n : ℕ} (hn : n ≤ M) (ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet n)
    (x : Row v r) :
    Separated.along hn ψ (specialize s a M (expectation s x)) =
      (ψ (read a.drift M (reading s a x))).val := by
  rw [specialize_read]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Insert
end
