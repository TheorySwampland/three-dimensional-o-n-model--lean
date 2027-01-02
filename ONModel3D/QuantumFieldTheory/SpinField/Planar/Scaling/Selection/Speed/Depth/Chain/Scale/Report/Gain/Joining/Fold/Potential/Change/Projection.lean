module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Change.Constant
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Correction.Operator
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Pass a centered estimate through one common finite projection and then restore both exponential tails. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Change

open Finset Filter Reference MeasureTheory
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Meet.Reading (positive project Hilbert record)
open Meet.Taylor (table)
open Recovery.Letter (Word)
open Chain.Scale.Report (distance distance_nonneg moment_le)
open Chain.Scale.Report.Gain.Interior (sharp sharp_change discarded_moment good discarded)
open Chain.Scale.Report.Gain.Carrier (Decays sharpen sharp_sum word_moment)
open Chain.Scale.Report.Gain.Carrier.Tier (sharpen_decays)
open Chain.Scale.Report.Gain.Carrier.Balance (partialWord partial_expand NormLE layers_tail)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed expand_one)
open Actual.Update (Layers)
open Actual.Reverse (Test normAt normAt_nonneg normAt_power)
open Real (exp)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p q : Letters A} {F : Layers A} {k J m n a : ℕ} {D C d y r : ℝ}
    (hp : ∀ L x, 0 < entries p L x) (hq : ∀ L x, 0 < entries q L x)

theorem expand_const (p : Letters A) (n : ℕ) (r : ℝ) :
    (Hilbert.tests p).expand (box n) (fun _ => r) = r • (Hilbert.tests p).one := by
  rw [← expand_one p (box n),← Meet.Correction.expand_apply,
    ← Meet.Correction.expand_apply,← map_smul]
  congr 1
  funext x
  simp only [Pi.smul_apply,smul_eq_mul,mul_one]

theorem constant_size (hp : ∀ L x, 0 < entries p L x) (hk : 0 < k)
    (h : NormLE p k D (r • (Hilbert.tests p).one)) : |r| ≤ D := by
  rw [← expand_const p 0 r] at h
  have hw := h.word hk hp
  have ht := hw.bound
  rw [UniqueCFT.Report.Law.mean_const] at ht
  exact (pow_le_pow_iff_left₀ (abs_nonneg _) hw.nonneg hk.ne').mp ht

theorem norm_sub {X Y : Test A n} (h : normAt p k (X-Y) ≤ D) :
    NormLE p k D ((Hilbert.tests p).expand (box n) X - (Hilbert.tests p).expand (box n) Y) := by
  rw [(Hilbert.tests p).expand_sub]
  exact ⟨Chain.Scale.Report.Gain.Carrier.Transport.expand_memLp ..,h⟩

theorem tail (hd : 0 < d) (hk : 2 ≤ k) (hF : Decays p k d C F)
    (h : C*exp (-(d*n)) ≤ D) :
    NormLE p k D (summed p F - (Hilbert.tests p).expand (box n) (partialWord F n)) := by
  rw [partial_expand]
  refine (layers_tail hk hd hF (n+1)).mono (le_trans ?_ h)
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (Nat.le_succ _)) hd.le))) (lpNorm_nonneg.trans (hF.column hd 0))

include hp hq in
theorem pass (hk : 2 ≤ k) (hd : 0 < d) (hF : Decays p k d C F)
    (h : NormLE p k D (summed p F-r • (Hilbert.tests p).one))
    (hN : 2*C*exp (-(d*n)) ≤ D)
    (hA : normAt q k (sharp p q (box n) (partialWord F n) - partialWord (sharpen p q F) n) ≤ D)
    (hB : normAt q k (sharp p q (box n) (fun _ => r) - fun _ => r) ≤ D) :
    NormLE q k (7*D) (summed q (sharpen p q F)-r • (Hilbert.tests q).one) := by
  have hi : 0 < k := by omega
  have hC := lpNorm_nonneg.trans (hF.column hd 0)
  have h₁ := tail hd hk hF ((mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left hC one_le_two) (Real.exp_pos _).le).trans hN)
  have hx := h₁.reverse.chain h hi
  rw [← expand_const p n r,(Hilbert.tests p).expand_sub] at hx
  have hg := norm_sub (gate_difference hp hq hi (partialWord F n) (r := r) hx.2)
  have hu := tail hd hk (sharpen_decays hp hq hi hF) hN
  have ht := ((hu.chain (norm_sub hA).reverse hi).chain hg hi).chain (norm_sub hB) hi
  rw [expand_const] at ht
  exact ht.mono (by linarith only)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Change
end
