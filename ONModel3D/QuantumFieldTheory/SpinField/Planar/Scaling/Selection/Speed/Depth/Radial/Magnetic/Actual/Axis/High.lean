module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Axis.Local

import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The local high-band estimate extends to all regular tests in the
common kernel, with one fixed input moment and a geometric rate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Axis

open Critical Filter Module Reference Reference.Action Reference.Action.Series
open Meet.Reading Meet.Reading.Orbit
open Meet.Restart.Layer (unitTest average)
open LocalTest (regular)
open Letter.Packet.Field (Model)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ} (v : Model Q Δ m A)


open Real (exp)
open Letter.Period.Local.Control (size_sub)
open Letter.Center.Test (orbit orbit_zero orbit_succ commute poisson green)
open Meet.Reading.Orbit.Moment (size size_nonneg)

variable {v} {H : ℤ → State v} {G : ℤ → Dual ℝ (Test v)}


open Letter.Packet (Controlled Decays Retraction invisible Extends piece piece_local piece_sum
  piece_absolute Localized frame weight_add)
open MeasureTheory
open Meet.Reading.Orbit renaming weight → stageWeight
open Meet.Reading.Orbit.Moment (price price_nonneg total)

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {J : Test v →ₗ[ℝ] V} {π P : Module.End ℝ (Test v)} {x : Test v}


theorem high (hd : Decays P (invisible π J)) (hP : Extends P)
    (h : Retraction π) (hj : Controlled J) (he : ∀ y, J (π y) = J y) :
    ∃ k p : ℕ, 2 ≤ p ∧ ∃ C r : ℝ, 0 ≤ C ∧ 0 < r ∧ r < 1 ∧
      ∀ x ∈ invisible π J, ∀ t : ℕ,
        ‖((P^t) x).val‖ ≤ C * r^t * size v.fixed k p x.val := by
  obtain ⟨a,D,r,hD,hr,hu,hm⟩ := hd 2 le_rfl
  obtain ⟨R,k,p,B,hp,hB,hh⟩ := window (v := v) h hj he
  have hw := zero_le_one.trans (weight_one a R)
  refine ⟨a+(k+1),p,hp,D * stageWeight a R * B,r,by positivity,hr,hu,?_⟩
  intro x hx t
  obtain ⟨f,hf,hs,hb⟩ := hh x hx
  let c := D * stageWeight a R * B * r^t
  have hsum := (total v.fixed (a+(k+1)) p hp x).mul_left c
  have ht := hP.power_sum hs t
  refine le_of_tendsto_of_tendsto ht.norm hsum ?_
  refine .of_forall fun s => (norm_sum_le ..).trans (Finset.sum_le_sum fun n _ => ?_)
  have hb' := hm t (R+n) _ (hf n).1 (hf n).2
  simp only [Nat.cast_ofNat,← toReal_eLpNorm,← Lp.norm_def] at hb'
  refine hb'.trans ?_
  have hn := zero_le_one.trans (weight_one a n)
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul (weight_add a R n) (hb n) (norm_nonneg _) (mul_nonneg hw hn))
    (mul_nonneg hD (pow_nonneg hr.le _))).trans_eq ?_
  change _ = c * price v.fixed (a+(k+1)) p x.val n
  unfold c price stageWeight
  rw [pow_add]
  ring

theorem high_zero (hd : Decays P (invisible π J)) (hP : Extends P)
    (h : Retraction π) (hj : Controlled J) (he : ∀ y, J (π y) = J y)
    (hf : Bounded v H) (hz : ∀ j, (H j).val ∈ invisible π J)
    (hs : ∀ j, (H (j+1)).val = P (H j).val) : H = 0 := by
  obtain ⟨k,p,hp,C,r,hC,hr,hu,hc⟩ := high (v := v) hd hP h hj he
  have ht (j : ℤ) (n : ℕ) : (H j).val = (P^n) (H (j-n)).val := by
    induction n generalizing j with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',mul_apply_eq_comp,show j - ↑(n+1) = j-1-n by omega,
        ← ih,← hs,sub_add_cancel]
  funext j
  apply Subtype.ext
  apply Subtype.ext
  change (H j).val.val = 0
  refine norm_le_zero_iff.mp (vanish hr hu j ?_)
  intro γ hγ
  obtain ⟨B,hB,hb⟩ := hf k p hp γ hγ
  refine ⟨C * B,by positivity,fun n => ?_⟩
  rw [ht j n]
  exact (hc _ (hz _) n).trans ((mul_le_mul_of_nonneg_left
    ((hb _).trans (mul_le_mul_of_nonneg_left (left_growth hγ.le j n) hB.le))
    (by positivity)).trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Axis
end
