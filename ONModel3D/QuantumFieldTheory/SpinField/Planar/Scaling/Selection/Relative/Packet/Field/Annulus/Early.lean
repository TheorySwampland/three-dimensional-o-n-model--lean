module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Initial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Limit
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Before the cylinder fits inside a root neighborhood,
the cost is bounded by its block volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Model

open Critical MeasureTheory Reference Meet.Reading Meet.Reading.Orbit
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Restart.Layer (advance block block_apply finite_lp translate translate_norm
  shiftMap shiftMap_apply)
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)
open LocalTest (regular regular_moment step_moment)

variable {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ} {A : Type}
    [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    (v : Model Q Δ m A) {p : ℕ}

theorem single_cost (F : regular v.fixed) (hp : 1 ≤ p) :
    lpNorm (advance v.homogeneous v.estimates F).val p v.q.toMeasure ≤
      (width m:ℝ)^3 * lpNorm F.val p v.q.toMeasure := by
  let B := block v.fixed v.homogeneous F
  have hm := regular_moment B p
  change lpNorm (Meet.Reading.Orbit.step v.fixed B.val) p v.q.toMeasure ≤ _
  refine le_trans (b := lpNorm B.val p v.q.toMeasure)
    (ENNReal.toReal_mono hm.ne (step_moment v.fixed B.val p hp)) ?_
  unfold B
  rw [block_apply]
  refine (finite_lp (box m) (fun i => translate v.homogeneous i F.val) hp
    (fun i _ => regular_moment (shiftMap v.fixed v.homogeneous i F) p)).trans_eq ?_
  simp only [translate_norm,Finset.sum_const,box_card,nsmul_eq_mul,Nat.cast_pow,width]

theorem early (F : regular v.fixed) (hp : 1 ≤ p) (k : ℕ) :
    lpNorm ((v.power k) F).val p v.q.toMeasure ≤
      ((width m:ℝ)^k)^3 * lpNorm F.val p v.q.toMeasure := by
  induction k with
  | zero => simp only [power,pow_zero,one_apply_eq_self,one_pow,one_mul,le_refl]
  | succ k ih =>
    rw [power,pow_succ' _ k,mul_apply_eq_comp]
    refine ((v.single_cost _ hp).trans (mul_le_mul_of_nonneg_left ih (by positivity))).trans_eq ?_
    rw [pow_succ' (width m:ℝ) k,mul_pow,mul_assoc]

theorem representative (F : regular v.fixed) {n : ℕ} (hf : Localized n F) :
    ∃ f : (↥(box n) → A) → ℝ, F.val = (Hilbert.tests v.q).expand (box n) f := by
  have hn : cubes.box n ⊆ box n := cubes.increase (Nat.le_succ n)
  let a := fun y => (source v.fixed).average (cubes.box n) y F.val
  refine ⟨a ∘ project hn,?_⟩
  rw [← (Hilbert.tests v.q).expand_refine hn]
  exact hf.symm.trans ((source v.fixed).localize_apply _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Model
end
