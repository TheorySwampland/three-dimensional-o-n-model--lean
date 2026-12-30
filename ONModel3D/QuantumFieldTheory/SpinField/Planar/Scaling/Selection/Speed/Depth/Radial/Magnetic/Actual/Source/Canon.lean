module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Source.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Signal.Series
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Budget
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Transport.Truncate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Transfer from an arbitrary layer realization to the canonical
projections. This allows a fixed linear observation of every solution. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Source

open Finset MeasureTheory Reference
open Meet.Reading (Hilbert)
open Real (exp)
open Chain.Scale.Report.Gain.Carrier
open Recovery.Letter (Word)
open scoped ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Letters A} {k : ℕ} {d D : ℝ}

def factor (d : ℝ) : ℝ := 2*(1-exp (-(d/2)))⁻¹

theorem factor_pos (hd : 0 < d) : 0 < factor d := by
  have h : exp (-(d/2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith only [hd])
  exact mul_pos two_pos (inv_pos.mpr (sub_pos.mpr h))

private theorem finite (hp : ∀ S x, 0 < entries p S x) (hk : 1 ≤ k) (hd : 0 < d)
    (r : ℕ) (f : Word A r → ℝ) :
    let X := (Hilbert.tests p).expand (box r) f
    Decays p k (d/2) (factor d*(exp (d*r)*lpNorm X k p.toMeasure)) (canon hp X) := by
  intro X
  let V := lpNorm X k p.toMeasure
  have hV : 0 ≤ V := lpNorm_nonneg
  have hX : MemLp X k p.toMeasure ∧ lpNorm X k p.toMeasure ≤ V :=
    ⟨Transport.expand_memLp _ _ _ _,le_rfl⟩
  have he : factor d*(exp (d*r)*V) = (2*exp (d*r)*V)*(1-exp (-(d/2)))⁻¹ := by unfold factor; ring
  change Decays p k (d/2) (factor d*(exp (d*r)*V)) (canon hp X)
  rw [he]
  refine canon_decays hp X hd ?_ (fun n => ?_)
  · refine (lp_localize hp hk _ hX).2.trans (le_mul_of_one_le_left hV ?_)
    exact one_le_mul_of_one_le_of_one_le (by norm_num) (Real.one_le_exp (by positivity))
  rcases le_or_gt r n with hn|hn
  · have hf (m : ℕ) (hm : r ≤ m) : (Hilbert.sample p hp).localize (box m) X = X :=
      (Hilbert.sample p hp).localize_expand (Critical.Cut.box_subset hm) f
    rw [hf (n+1) (by omega),hf _ hn,sub_self,← toReal_eLpNorm,eLpNorm_congr_ae (Lp.coeFn_zero _ _ _),
      eLpNorm_zero,ENNReal.toReal_zero]
    positivity
  rw [sub_eq_add_neg]
  refine (lp_add hk (lp_localize hp hk _ hX) (lp_neg (lp_localize hp hk _ hX))).2.trans ?_
  have h₁ : 1 ≤ exp (d*r)*exp (-(d*(n+1:ℕ))) := by
    rw [← Real.exp_add,← sub_eq_add_neg]
    exact Real.one_le_exp (sub_nonneg.mpr
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) hd.le))
  refine (le_mul_of_one_le_right (add_nonneg hV hV) h₁).trans_eq ?_
  ring

theorem Bound.canonical {X : Hilbert p} (h : Bound p k d D X)
    (hp : ∀ S x, 0 < entries p S x) (hk : 1 ≤ k) (hd : 0 < d) :
    Decays p (2*k) (d/2) (factor d*D) (canon hp X) := by
  obtain ⟨w,hw,rfl⟩ := h
  have hsum := hw.summable.mul_left (factor d)
  have ht := Spin.Signal.series_decays hp hk (half_pos hd) hsum
    (X := fun r => (Hilbert.tests p).expand (box r) (w r)) fun r =>
      finite hp (by omega) hd r (w r)
  refine ht.mono le_rfl le_rfl ?_
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hw.bound (factor_pos hd).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Source
end
