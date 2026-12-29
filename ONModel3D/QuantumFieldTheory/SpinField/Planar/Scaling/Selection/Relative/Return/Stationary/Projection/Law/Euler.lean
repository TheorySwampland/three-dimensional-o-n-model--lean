module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Stationary.Projection.Law.Arc
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Stationary.Projection.Law.Derivative

/-! Differentiate the stationary test equation along a genuine arc.
The Green solution converts the derivative of the law on a test into
the derivative of the posterior on its Poisson solution. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period

open Reference Reference.LocalTest Reference.Action Reference.Action.Series
open Meet.Restart.Layer (unitTest)
open Packet.Field Module MvPowerSeries Measured
open UniqueCFT.Rigidity.Arc (Jet QuotientRing RealJet)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A} (s : Low.Setup v r)
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    {M n : ℕ} (hn : n ≤ M) (ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet n)

theorem packet_euler_transfer (f : regular v.fixed) :
    euler n (a.arcRead ψ (Center.reading s.dynamics.Q (embed f))) =
      ∑ i, a.arcVelocity hn ψ i * a.arcRead ψ (Center.reading s.dynamics.Q
        (partialTransfer i (Return.Local.posterior s) (packetGreen s f))) := by
  let D := s.dynamics.Q
  let T := Return.Local.posterior s
  let x := packetGreen s f
  let ρ := a.arcRead ψ
  let w := a.arcVelocity hn ψ
  let J (i : Fin r) (y : Series (Fin r) (regular v.fixed)) :=
    ρ (Center.reading (seriesPartial i D) y)
  have hstat (y : Series (Fin r) (regular v.fixed)) :
      ρ (Center.reading D (T y)) = ρ (Center.reading D y) :=
    congrArg (fun q => (ψ q).val) (packet_stationary_read s a M y).symm
  have hchain (y : Series (Fin r) (regular v.fixed)) :
      euler n (ρ (Center.reading D y)) =
        ∑ i, w i * (J i y + ρ (Center.reading D (seriesPartial i y))) := by
    rw [a.arc_euler hn ψ]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [reading_partial,map_add]
  have he : euler n (ρ (Center.reading D x)) = euler n (ρ (Center.reading D (T x))) :=
    congrArg (euler n) (hstat x).symm
  rw [hchain x,hchain (T x)] at he
  simp_rw [partialTransfer_apply _ T x,map_add,hstat,mul_add,Finset.sum_add_distrib] at he
  have hf (i : Fin r) : J i x - J i (T x) = J i (embed f) := by
    have hz : Center.reading (seriesPartial i D) (embed (unitTest v.estimates)) = 0 :=
      reading_partial_constant i D _ s.dynamics.law.normalized
    change ρ (Center.reading (seriesPartial i D) x) -
      ρ (Center.reading (seriesPartial i D) (T x)) = ρ (Center.reading (seriesPartial i D) (embed f))
    rw [← map_sub,← map_sub,packetGreen_poisson s f,map_sub,map_smul,hz,smul_zero,sub_zero]
  calc
    _ = ∑ i, w i * J i (embed f) := by
      change euler n (ρ (Center.reading D (embed f))) = _
      rw [hchain]
      simp only [seriesPartial_embed,map_zero,add_zero]
    _ = (∑ i, w i * J i x) - (∑ i, w i * J i (T x)) := by
      simp only [← hf,mul_sub,Finset.sum_sub_distrib]
    _ = _ := by
      rw [← add_assoc] at he
      have hc := add_right_cancel he
      exact sub_eq_iff_eq_add.mpr (hc.trans (add_comm _ _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period
end
