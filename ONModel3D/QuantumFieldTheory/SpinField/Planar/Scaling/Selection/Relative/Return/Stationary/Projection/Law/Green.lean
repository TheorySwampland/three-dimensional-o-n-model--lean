module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Mode
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Center.Poisson

/-! Lift the ordinary centered Green sum through the actual formal
posterior, with its positive-order part raising the order of contact. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period

open Reference Reference.LocalTest Reference.Action Reference.Action.Series
open Meet.Reading Meet.Reading.Orbit Meet.Reading.Orbit.Insertion
open Meet.Restart.Layer (unitTest average average_unit reverse_mean)
open Packet.Field Module MvPowerSeries
open Finset

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A} (s : Low.Setup v r)

def packetGreenTail : End (MvPowerSeries (Fin r) ℝ) (Series (Fin r) (regular v.fixed)) :=
  Return.Local.posterior s - linear (LocalTest.reverse v.estimates)

theorem packetGreenTail_zero (x : Series (Fin r) (regular v.fixed)) :
    term 0 (packetGreenTail s x) = 0 := by
  rw [packetGreenTail,LinearMap.sub_apply,map_sub,Return.Local.posterior,lift_initial,
    term_linear,(s.dynamics.posterior s.dynamics.potential s.dynamics.initial).approaches.start,
    sub_self]

theorem packetGreen_exists (f : regular v.fixed) :
    ∃! x : Series (Fin r) (regular v.fixed),
      linear (Center.Test.green v.estimates) (embed f + packetGreenTail s x) = x := by
  apply Center.contract
  intro x y k h
  exact ((Center.same_refl (k+1) (embed f)).add
    (Mark.Shift.gain (packetGreenTail_zero s) h)).linear _

def packetGreen (f : regular v.fixed) : Series (Fin r) (regular v.fixed) :=
  (packetGreen_exists s f).exists.choose

def packetGreenConstant (f : regular v.fixed) : MvPowerSeries (Fin r) ℝ :=
  evaluate (average v.fixed) (embed f + packetGreenTail s (packetGreen s f))

theorem packetGreen_poisson (f : regular v.fixed) :
    packetGreen s f - Return.Local.posterior s (packetGreen s f) =
      embed f - packetGreenConstant s f • embed (unitTest v.estimates) := by
  let x := packetGreen s f
  let y := embed f + packetGreenTail s x
  have hx : linear (Center.Test.green v.estimates) y = x :=
    (packetGreen_exists s f).exists.choose_spec
  have h (d : Fin r →₀ ℕ) :
      term d (x - linear (LocalTest.reverse v.estimates) x) =
        term d (y - evaluate (average v.fixed) y • embed (unitTest v.estimates)) := by
    rw [map_sub,term_linear,← hx,term_linear,map_sub,term_smul,
      Finset.sum_eq_single_of_mem (d,0) (by simp)]
    · rw [initial,evaluate_coeff,Center.Test.commute]
      exact (Center.Test.poisson v.estimates).inverse (term d y)
    · intro b hb hne
      rw [term_embed,ite_eq_right,smul_zero]
      intro h0
      exact hne (Prod.ext (by simpa [h0] using mem_antidiagonal.mp hb) h0)
  have he : x - linear (LocalTest.reverse v.estimates) x =
      y - evaluate (average v.fixed) y • embed (unitTest v.estimates) :=
    Series.ext h
  change x - Return.Local.posterior s x = embed f -
    evaluate (average v.fixed) y • embed (unitTest v.estimates)
  calc
    _ = (x - linear (LocalTest.reverse v.estimates) x) -
        (Return.Local.posterior s x - linear (LocalTest.reverse v.estimates) x) := by abel
    _ = _ := by
      rw [he]
      simp only [y,packetGreenTail,LinearMap.sub_apply]
      abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period
end
