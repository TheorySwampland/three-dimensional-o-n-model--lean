module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Stationary.Projection.Law
import Mathlib.Tactic.Abel

/-! The Euler response of a moving letter test includes its own formal derivative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Insert

open Critical NonGaussian Reference Reference.LocalTest Reference.Action Reference.Action.Series
open Letter.Period Letter.Packet.Field Module MvPowerSeries Measured
open Meet.Restart.Layer (unitTest average)
open UniqueCFT.Rigidity.Arc (QuotientRing RealJet)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A} (s : Low.Setup v r)

theorem green_exists (x : Series (Fin r) (regular v.fixed)) :
    ∃! g : Series (Fin r) (regular v.fixed),
      linear (Letter.Center.Test.green v.estimates) (x + packetGreenTail s g) = g := by
  apply Letter.Center.contract
  intro g h k he
  exact ((Letter.Center.same_refl (k+1) x).add
    (Letter.Period.Mark.Shift.gain (packetGreenTail_zero s) he)).linear _

def green (x : Series (Fin r) (regular v.fixed)) : Series (Fin r) (regular v.fixed) :=
  (green_exists s x).exists.choose

def greenConstant (x : Series (Fin r) (regular v.fixed)) : MvPowerSeries (Fin r) ℝ :=
  evaluate (average v.fixed) (x + packetGreenTail s (green s x))

/-- The constant part of the centered Green decomposition is evaluated on
the same moving formal test as the positive-order part. -/
theorem green_poisson (x : Series (Fin r) (regular v.fixed)) :
    green s x - Return.Local.posterior s (green s x) =
      x - greenConstant s x • embed (unitTest v.estimates) := by
  let g := green s x
  let y := x + packetGreenTail s g
  have hg : linear (Letter.Center.Test.green v.estimates) y = g :=
    (green_exists s x).exists.choose_spec
  have he : g - linear (LocalTest.reverse v.estimates) g =
      y - evaluate (average v.fixed) y • embed (unitTest v.estimates) := by
    apply Series.ext
    intro d
    rw [map_sub, term_linear, ← hg, term_linear, map_sub, term_smul,
      Finset.sum_eq_single_of_mem (d,0) (by simp)]
    · rw [initial, evaluate_coeff, Letter.Center.Test.commute]
      exact (Letter.Center.Test.poisson v.estimates).inverse (term d y)
    · intro b hb hne
      rw [term_embed, ite_eq_right, smul_zero]
      intro h0
      exact hne (Prod.ext (by simpa [h0] using Finset.HasAntidiagonal.mem_antidiagonal.mp hb) h0)
  change g - Return.Local.posterior s g = x -
    evaluate (average v.fixed) y • embed (unitTest v.estimates)
  calc
    _ = (g - linear (LocalTest.reverse v.estimates) g) -
        (Return.Local.posterior s g - linear (LocalTest.reverse v.estimates) g) := by abel
    _ = _ := by
      rw [he]
      simp only [y, packetGreenTail, LinearMap.sub_apply]
      abel

variable (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
    (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    {M n : ℕ} (hn : n ≤ M) (ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet n)

/-- Transfer the derivative of the stationary law to the posterior, and
retain the explicit derivative of the moving input. -/
theorem transfer (x : Series (Fin r) (regular v.fixed)) :
    euler n (a.arcRead ψ (Letter.Center.reading s.dynamics.Q x)) =
      ∑ i, a.arcVelocity hn ψ i * a.arcRead ψ (Letter.Center.reading s.dynamics.Q
        (seriesPartial i x + partialTransfer i (Return.Local.posterior s) (green s x))) := by
  let D := s.dynamics.Q
  let T := Return.Local.posterior s
  let g := green s x
  let ρ := a.arcRead ψ
  let w := a.arcVelocity hn ψ
  let J (i : Fin r) (y : Series (Fin r) (regular v.fixed)) :=
    ρ (Letter.Center.reading (seriesPartial i D) y)
  have hstat (y : Series (Fin r) (regular v.fixed)) :
      ρ (Letter.Center.reading D (T y)) = ρ (Letter.Center.reading D y) :=
    congrArg (fun q => (ψ q).val) (packet_stationary_read s a M y).symm
  have hchain (y : Series (Fin r) (regular v.fixed)) :
      euler n (ρ (Letter.Center.reading D y)) =
        ∑ i, w i * (J i y + ρ (Letter.Center.reading D (seriesPartial i y))) := by
    rw [a.arc_euler hn ψ]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [reading_partial, map_add]
  have he : euler n (ρ (Letter.Center.reading D g)) = euler n (ρ (Letter.Center.reading D (T g))) :=
    congrArg (euler n) (hstat g).symm
  rw [hchain g, hchain (T g)] at he
  simp_rw [partialTransfer_apply _ T g, map_add, hstat, mul_add, Finset.sum_add_distrib] at he
  have hf (i : Fin r) : J i g - J i (T g) = J i x := by
    have hz : Letter.Center.reading (seriesPartial i D) (embed (unitTest v.estimates)) = 0 :=
      reading_partial_constant i D _ s.dynamics.law.normalized
    change ρ (Letter.Center.reading (seriesPartial i D) g) -
      ρ (Letter.Center.reading (seriesPartial i D) (T g)) =
        ρ (Letter.Center.reading (seriesPartial i D) x)
    rw [← map_sub, ← map_sub, green_poisson s x, map_sub, map_smul, hz, smul_zero, sub_zero]
  have htransfer :
      (∑ i, w i * J i x) =
        ∑ i, w i * ρ (Letter.Center.reading D (partialTransfer i T g)) := by
    calc
      _ = (∑ i, w i * J i g) - (∑ i, w i * J i (T g)) := by
        simp only [← hf, mul_sub, Finset.sum_sub_distrib]
      _ = _ := by
        rw [← add_assoc] at he
        exact sub_eq_iff_eq_add.mpr ((add_right_cancel he).trans (add_comm _ _))
  change euler n (ρ (Letter.Center.reading D x)) =
    ∑ i, w i * ρ (Letter.Center.reading D (seriesPartial i x + partialTransfer i T g))
  rw [hchain x]
  simp only [map_add, mul_add, Finset.sum_add_distrib, htransfer]
  exact add_comm _ _

def response (w : Neutral s) (x : Series (Fin r) (regular v.fixed)) (i : Fin r) :
    Series (Fin r) (regular v.fixed) :=
  seriesPartial i x + packetResponse s (w.column i) (green s x)

theorem response_euler (w : Neutral s)
    {ν : Collision.State} {S : LatticeFamily} {p : RealTest}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (he : Low.Outer v)
    (x : Series (Fin r) (regular v.fixed)) :
    euler n (a.arcRead ψ (Letter.Center.reading s.dynamics.Q x)) =
      ∑ i, a.arcVelocity hn ψ i * a.arcRead ψ (Letter.Center.reading s.dynamics.Q
        (response s w x i)) := by
  rw [transfer s a hn ψ x]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hz (L : Dual ℝ (regular v.fixed)) :
      a.eval M (evaluate (L.comp (packetGradient (v := v) 0)) (w.column i)) =
        a.eval M (evaluate (L.comp (packetGradient (v := v) 0)) (packetTangent s i)) :=
    ((w.identify a M hν hS hp hQ he (fun j g => packet_stationary_tangent s a M j 0 g)).1 i L).symm
  have h := congrArg (fun u => (ψ u).val)
    (packetResponse_read s a M i (w.column i) hz (green s x)).symm
  change a.arcRead ψ (Letter.Center.reading s.dynamics.Q
    (partialTransfer i (Return.Local.posterior s) (green s x))) =
    a.arcRead ψ (Letter.Center.reading s.dynamics.Q (packetResponse s (w.column i) (green s x))) at h
  simp only [response, map_add, h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Insert
end
