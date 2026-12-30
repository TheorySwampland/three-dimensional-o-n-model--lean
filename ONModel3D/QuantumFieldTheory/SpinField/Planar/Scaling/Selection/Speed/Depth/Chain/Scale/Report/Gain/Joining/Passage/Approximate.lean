module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Flow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Norm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Transport.Moment
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Uniform projection increments from approximate local readings,
and the moment budget for a block followed by one posterior. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

open Finset MeasureTheory Reference Carrier
open Meet.Reading (Hilbert)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Word)
open Balance (NormLE FixedOn)
open Tier (Slim lo)
open Real (exp)
open scoped Classical

namespace Passage

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Letters A} {V : Hilbert p} {k m : ℕ} {d D : ℝ}

/-- No loss of exponent is needed in converting finite-word errors
to increments of the conditional expectations. -/
theorem steps_of_approximation (hp : ∀ S x, 0 < entries p S x) (hk : 1 ≤ k) (hd : 0 < d)
    (hV : NormLE p k D V) (n : ℕ)
    (h : ∀ r ≥ n, ∃ W : Hilbert p, FixedOn hp r W ∧ NormLE p k (D*exp (-(d*r))) (V-W)) :
    Slim hp k d (2*exp (d*n)*D) V := by
  have hD : 0 ≤ D := lpNorm_nonneg.trans hV.2
  have he : 1 ≤ exp (d*n) := Real.one_le_exp (by positivity)
  refine ⟨⟨hV.1,hV.2.trans (le_mul_of_one_le_left hD
    (one_le_mul_of_one_le_of_one_le (by norm_num) he))⟩,fun r => ?_⟩
  by_cases hr : n ≤ r
  · obtain ⟨W,hw,he'⟩ := h r hr
    have hu := (Tier.step_lp (hp := hp) hk he' r (r+1)).2
    rw [map_sub,map_sub,hw r le_rfl,hw (r+1) (by omega),sub_sub_sub_cancel_right] at hu
    refine hu.trans ?_
    rw [← two_mul]
    exact (le_mul_of_one_le_left (by positivity) he).trans_eq (by ring)
  have ha : 1 ≤ exp (d*n) * exp (-(d*r)) := by
    rw [← Real.exp_add,← sub_eq_add_neg,← mul_sub]
    exact Real.one_le_exp (mul_nonneg hd.le (sub_nonneg.mpr (Nat.cast_le.mpr (by omega))))
  refine (Tier.step_lp hk hV r (r+1) (hp := hp)).2.trans ?_
  exact (show D+D = 2*D by ring).trans_le
    ((le_mul_of_one_le_right (by positivity) ha).trans_eq (by ring))

variable [Nonempty A] {K : Channel (width m) A}

theorem advance_bound (hh : Homogeneous p) (hp : ∀ S x, 0 < entries p S x)
    (hs : K.push p = p) (hk : 1 ≤ k) (hV : NormLE p k D V) :
    NormLE p k ((box m).card*D) (Carrier.advance hh hp hs V) := by
  have hB : NormLE p k ((box m).card*D) (blockSum hh m V) := by
    rw [blockSum_apply]
    simpa only [card_univ,Fintype.card_coe] using
      (NormLE.sum (f := fun i : ↥(box m) => Meet.Restart.Layer.translate hh i.val V)
        univ hk (fun i _ => hV.shift hh i.val))
  have h := Transport.posterior_moment hp hs (blockSum hh m V) k hk
  refine ⟨h.trans_lt hB.1,le_trans ?_ hB.2⟩
  rw [← toReal_eLpNorm,← toReal_eLpNorm]
  exact ENNReal.toReal_mono hB.1.ne h

end Passage

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
