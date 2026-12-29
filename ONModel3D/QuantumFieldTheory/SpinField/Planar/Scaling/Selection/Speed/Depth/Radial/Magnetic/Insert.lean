module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Insert.Price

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

open Filter Chain.Scale
open UniqueCFT.Rigidity.Arc (complexSeries scalar)
open scoped Topology Chain.Scale.Nearby

variable (w : Neutral s) {ν : Collision.State} {S : LatticeFamily} {p : RealTest}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (he : Low.Outer v)
    (hG : ∀ M : ℕ, ∃ H : Matrix (Fin r) (Fin r) (Separated.Quotient a.drift M),
      Hᵀ = H ∧ H * a.measured M w.increment = (a.measured M w.increment)ᵀ * H ∧
      H.map (Separated.residue a.experiment.zero) = 1)

include hν hS hp hQ he hG

theorem trials (M : ℕ) :
    Nonempty (Period.Test a.drift (mark s a (response s w) w.increment)
      a.experiment.zero (1 : Matrix (Fin r) (Fin r) ℝ) M) := by
  obtain ⟨_,hH,hU,hbase⟩ := hG M
  exact physical s a w hν hS hp hQ he M hH hU hbase

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : ℝ → Root A r → List (Fin r) → ℝ} {C : ℝ}

/-- The same normalized variation supplies the analytic table on
the entire alphabet and the feedback test. Each fixed moment can
be priced before choosing the table weights. -/
theorem analytic (B : Meet.Reading.Tests A E) (Λ : Meet.Reading.Exhaustion)
    (cost : ℕ → ℕ → ℝ) (hC : 0 < C)
    (hD : ∀ u t, 0 ≤ u → u < t → t ≤ 1 → ∀ z l i, W t z (l ++ [i]) ≤ C/(t-u) * W u z l)
    (hW : ∀ t, 0 ≤ t → t ≤ 1 → ∀ z l, ‖value s a w z l‖ ≤ W t z l)
    (hM : ∀ i j, W 0 (.inr (i,j)) [] ≤ C) :
    Selection.Scale.OneLoss (mark s a (response s w) w.increment) ∧
    ∃ c : Letter.Pattern A → ℝ,
      (∀ x, 0 < c x) ∧ (∀ x, c x ≤ 1) ∧ (∀ x, c x * ‖B.word x.1 x.2‖ ≤ 1) ∧
      Tendsto (fun x => c x * ‖B.word x.1 x.2‖) cofinite (𝓝 0) ∧
      (∀ k, ∃ J ≥ (0:ℝ), ∀ x,
        c x * (∑ n ∈ Finset.range (Cost.depth Λ x), |cost k n| ^ k) ≤ J) ∧
      ∃ Z : (Fin r → ℝ) → Nearby.TableSpace A, AnalyticAt ℝ Z 0 ∧
        ∀ x, complexSeries (Fin r) (MvPowerSeries.C (c x) * subst a.inverse
          (Center.Test.words v.estimates s.dynamics.Q x)) - scalar (fun u => Z u x) ∈
          forceIdeal (fun i => complexSeries (Fin r) (a.drift i)) := by
  have hm := one_loss s a w hC hD hW hM
  refine ⟨hm,Insert.lift s a (direction s a (response s w)) B Λ cost
    (W := fun u z => W u (.inl z)) hC (fun u t hu h ht z l => hD u t hu h ht (.inl z) l)
    ?_ (actual_equation s a w hν hS hp hQ he)
    (Period.discrete (trials s a w hν hS hp hQ he hG)) hm.growth⟩
  intro t ht hu z l
  rw [value_letter]
  exact hW t ht hu _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Insert
end
