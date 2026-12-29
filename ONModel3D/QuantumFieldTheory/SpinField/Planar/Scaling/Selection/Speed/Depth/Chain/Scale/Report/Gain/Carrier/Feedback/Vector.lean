module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Feedback.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Energy.Row
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Fisher.Cross
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The finite feedback is an inner product with a centered vector of
the actual letter law. This allows a rearrangement of the layers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Feedback

open Finset MeasureTheory Reference
open Meet.Reading (Hilbert project)
open Meet.Taylor (table kernel)
open Real (exp)
open Recovery.Layer.Band
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Gain.Interior (pairing)
open UniqueCFT.Report (Law)
open scoped Classical InnerProductSpace

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

theorem expand_one (q : Letters A) (S : Finset Site) :
    (Hilbert.tests q).expand S (fun _ => 1) = (Hilbert.tests q).one := by
  have hc : ⇑(Hilbert.tests q).one =ᵐ[q.toMeasure] (fun _ => (1:ℝ)) := by
    simpa only [Set.indicator_univ] using!
      @indicatorConstLp_coeFn _ _ _ 2 q.toMeasure _ _
        MeasurableSet.univ (measure_ne_top _ _) (1:ℝ)
  exact Lp.ext ((Meet.Terminal.evaluate_word q S (fun _ => 1)).trans hc.symm)

theorem pairing_one {r : ℕ} {K : Channel (width r) A} {q : Letters A}
    (hc : Meet.Mixing.Interior K) (hq : ∀ W x, 0 < entries q W x) (s : ℕ) (F : Word A s → ℝ) :
    pairing hc hq s F (fun _ => 1) = 0 := by
  unfold pairing
  rw [Meet.Coefficient.feedback_apply]
  simp only [mul_one,Law.mean_const,sub_self]

theorem vector {r : ℕ} {K : Channel (width r) A} {q : Letters A}
    (hc : Meet.Mixing.Interior K) (hq : ∀ W x, 0 < entries q W x) (s : ℕ) (F : Word A s → ℝ)
    {T : ℝ} (hT : 0 ≤ T) (hF : ∀ x, |F x| ≤ T) :
    ∃ Φ : Hilbert q, ‖Φ‖ ≤ 2*T ∧ ⟪Φ,(Hilbert.tests q).one⟫_ℝ = 0 ∧
      ∀ G : Word A (Tree.combine s r) → ℝ, pairing hc hq s F G =
        ⟪Φ,(Hilbert.tests q).expand (box (Tree.combine s r)) G⟫_ℝ := by
  let V := box (Tree.combine s r)
  let P := table q hq V
  let C := kernel (Meet.Terminal.support hc s)
  let X (x : Word A (Tree.combine s r)) := F (Tree.extract (Tree.le_combine s r) x)
  let U (x : Word A (Tree.combine s r)) := (C x).mean fun y => (P.posterior C y).mean X
  let φ := X-U
  have hpair (G : Word A (Tree.combine s r) → ℝ) : pairing hc hq s F G =
      ⟪(Hilbert.tests q).expand V φ,(Hilbert.tests q).expand V G⟫_ℝ := by
    rw [← Meet.Fisher.expand_pair hq]
    change Meet.Coefficient.feedback P C G X = P.mean fun x => (X x-U x)*G x
    rw [Variation.covariance,← Law.mean_sub]
    exact congrArg P.mean (funext fun x => (sub_mul _ _ _).symm)
  refine ⟨(Hilbert.tests q).expand V φ,?_,?_,hpair⟩
  · rw [← Meet.Fisher.expand_second hq]
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    have hφ (x : Word A (Tree.combine s r)) : |φ x| ≤ 2*T := by
      have hU : |U x| ≤ T := Law.abs_mean_bound _ fun y => Law.abs_mean_bound _ fun z => hF _
      exact (abs_sub (X x) (U x)).trans ((add_le_add (hF _) hU).trans_eq (two_mul T).symm)
    refine (P.mean_mono fun x => ?_).trans_eq (P.mean_const ((2*T)^2))
    exact (sq_abs (φ x)).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (hφ x) 2)
  · rw [← expand_one q V,← hpair]
    exact pairing_one hc hq s F

/-- The whole local vector represented by its layers. -/
def summed (q : Letters A) (f : ∀ r, Word A r → ℝ) : Hilbert q :=
  ∑' l : ℕ, (Hilbert.tests q).expand (box l) (f l)

def cutoff (q : Letters A) (f : ∀ r, Word A r → ℝ) (n : ℕ) : Hilbert q :=
  ∑ l ∈ range (n/16+1), (Hilbert.tests q).expand (box l) (f l)

variable {q : Letters A} {f : ∀ r, Word A r → ℝ} {k : ℕ} {d D : ℝ}

theorem layer_norm (hk : 1 ≤ k) (l : ℕ) :
    ‖(Hilbert.tests q).expand (box l) (f l)‖ ≤ layer_size q (2*k) f l := by
  refine Meet.Reading.Orbit.Moment.two_le (by omega) (MemLp.of_bound
    (Lp.memLp _).aestronglyMeasurable (∑ x, ‖f l x‖) ?_)
  filter_upwards [Meet.Terminal.evaluate_word q (box l) (f l)] with w hw
  rw [hw]
  exact single_le_sum (f := fun y => ‖f l y‖) (fun _ _ => norm_nonneg _) (mem_univ _)

theorem layer_total (hd : 0 < d) (hf : Decays q k d D f) (S : Finset ℕ) :
    ∑ l ∈ S, layer_size q k f l ≤ D := by
  refine (sum_le_sum fun l _ => ?_).trans ((hf.summable.sum_le_tsum S fun l _ =>
    mul_nonneg (Real.exp_nonneg _) lpNorm_nonneg).trans hf.bound)
  exact le_mul_of_one_le_left lpNorm_nonneg (Real.one_le_exp (by positivity))

theorem cutoff_error (hd : 0 < d) (hk : 1 ≤ k) (hf : Decays q (2*k) d D f) (n : ℕ) :
    ‖summed q f-cutoff q f n‖ ≤ D*exp (-(d*(n/16+1:ℕ))) := by
  let a (l : ℕ) := (Hilbert.tests q).expand (box l) (f l)
  let u (l : ℕ) := exp (d*(l:ℝ))*layer_size q (2*k) f l
  have hu (l : ℕ) : 0 ≤ u l := mul_nonneg (Real.exp_nonneg _) lpNorm_nonneg
  have ha (l : ℕ) : ‖a l‖ ≤ exp (-(d*l))*u l := by
    refine (layer_norm hk l).trans_eq ?_
    unfold u
    rw [← mul_assoc,← Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul]
  have hs : Summable a := by
    refine (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun l => (ha l).trans ?_)
      hf.summable).of_norm
    exact mul_le_of_le_one_left (hu l) (Real.exp_le_one_iff.mpr (by
      exact neg_nonpos.mpr (by positivity)))
  let M := n/16+1
  have htail : summed q f-cutoff q f n = ∑' j : ℕ, a (j+M) :=
    (eq_sub_of_add_eq' (hs.sum_add_tsum_nat_add M)).symm
  have hshift : Summable fun j : ℕ => u (j+M) := (summable_nat_add_iff M).mpr hf.summable
  rw [htail]
  have hle (j : ℕ) : ‖a (j+M)‖ ≤ exp (-(d*M))*u (j+M) := by
    refine (ha _).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.le_add_left M j)) hd.le))) (hu _))
  refine (tsum_of_norm_bounded (hshift.mul_left _).hasSum hle).trans ?_
  rw [tsum_mul_left,mul_comm]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ hf.bound) (Real.exp_nonneg _)
  have h := hf.summable.sum_add_tsum_nat_add M
  exact (le_add_of_nonneg_left (sum_nonneg fun l _ => hu l)).trans_eq h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Feedback
end
