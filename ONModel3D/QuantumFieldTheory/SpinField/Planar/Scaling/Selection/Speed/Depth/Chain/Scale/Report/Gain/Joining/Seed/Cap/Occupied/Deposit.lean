module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Raw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Uncut

/-! Calculate the atom required by the reversal on a partial
activation. The unused letters integrate to one before reversal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied

open Finset Reference Translation.Vacuum Spherical.Pressure.Fusion
open Shield.Frontier.Letter (Attached)
open Joining.Precision.Partition (free)
open scoped Classical

open MeasureTheory Critical
open Network Network.Flow
open Shield.Frontier.Letter.Activation
open Shield.Frontier.Letter.Activation.Record
open Scaling.Selection.Letter.Period.Magnetic (N)
open Translation (Tilt Positive)
open Translation.Reversal (evaluate)
variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {T : Tilt A} {τ : ℝ} {μ : FieldLaw 2} {B : Sensor (Field 2) A}

theorem marginal_entry {s : Finset Site} (hs : s ⊆ T.zone) (q : ↥s → A) :
    marginal T (entries T.base T.zone) s q = entries T.base s q := by
  let f := fun y : ↥s → A => if y = q then (1:ℝ) else 0
  have h (w : Site → A) :
      f (s.restrict w) = (f ∘ forgetWord T s) (T.zone.restrict w) := by
    refine congrArg f ?_
    funext i
    change _ = Translation.complete T.zone (T.zone.restrict w) i.val
    rw [Translation.complete,dite_eq_left (hs i.property)]
    rfl
  have hh := (Joining.expect_word h T.base).symm.trans
    (Joining.expect_word (F := f) (f := fun w => f (s.restrict w)) (fun _ => rfl) T.base)
  simpa only [Meet.Mixing.mean,f,Function.comp_apply,mul_ite,mul_one,mul_zero,
    sum_ite_eq',mem_univ,ite_true,marginal] using hh

theorem partial_atom (hb : T.base = B.draw μ) {s : Finset Site}
    (hs : s ⊆ T.zone) (q : ↥s → A) :
    marginal T (entries T.base T.zone) s q =
      ∫ ω, ∏ i : ↥s, (B.read ω i.val).mass (q i) ∂μ.toMeasure := by
  rw [marginal_entry hs,hb,B.draw_entries]

omit [Fintype A] [Nonempty A] [MeasurableSingletonClass A] in
theorem real_atoms (hp : Positive T τ) (i : Site) (a : A) : (T.u i a τ).im = 0 := by
  by_cases hi : i ∈ T.zone
  · exact (hp i hi a).1
  rw [T.off i hi]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied
end
