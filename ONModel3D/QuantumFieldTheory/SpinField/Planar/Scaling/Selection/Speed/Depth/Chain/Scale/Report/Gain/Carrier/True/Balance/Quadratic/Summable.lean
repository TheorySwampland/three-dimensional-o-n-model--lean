module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Quadratic.Precision
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Flow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Couple.Layer
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exponential layer estimates give quantitative approximation by
finite sums and by conditional expectations on growing words. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset MeasureTheory Reference UniqueCFT.Report
open Meet.Taylor (table logChange)
open Meet.Reading (Hilbert project)
open Recovery.Letter (Word)
open Real (exp)
open scoped Classical

variable {P : Precision} {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p q : Letters A} {hp : ∀ S x, 0 < entries p S x} {hq : ∀ S x, 0 < entries q S x}
    {i j n k r N : ℕ} {V : Finset Site} {d D : ℝ}

open Feedback (summed)
open Tier (Slim lo)
open Filter
open scoped Topology
variable {f g : ∀ r, Word A r → ℝ} {X Y Z : Hilbert p}

theorem slim_layers (hp : ∀ S x, 0 < entries p S x) (hk : 2 ≤ k)
    (hd : 0 < d) (hf : Decays p k d D f) :
    Slim hp k d (2*D) (summed p f) := by
  have h₂ : HasSum (fun l => (Hilbert.tests p).expand (box l) (f l)) (summed p f) :=
    Transport.summed_hasSum (k := 1) hd le_rfl (hf.mono (by omega) le_rfl le_rfl)
  have hk' : 1 ≤ k := by omega
  refine Slim.limit hk' h₂.tendsto_sum_nat (.of_forall fun N => ?_)
  have he (j : ℕ) : NormLE p k (layer_size p k f j) ((Hilbert.tests p).expand (box j) (f j)) :=
    ⟨Transport.expand_memLp ..,le_rfl⟩
  refine (Slim.sum hk' (range N) fun j _ => (fixed_expand hp (f j)).slim hk' hd (he j)).mono le_rfl ?_
  have ht := (hf.summable.sum_le_tsum (range N) (fun _ _ =>
    mul_nonneg (Real.exp_pos _).le lpNorm_nonneg)).trans hf.bound
  simpa only [mul_sum,← mul_assoc,layer_size] using! mul_le_mul_of_nonneg_left ht zero_le_two

omit [Fintype A] [MeasurableSingletonClass A] in
theorem norm_finset {I : Type} {U : I → Hilbert p} {B : I → ℝ} (s : Finset I)
    (hk : 1 ≤ k) (h : ∀ j ∈ s, NormLE p k (B j) (U j)) :
    NormLE p k (∑ j ∈ s, B j) (∑ j ∈ s, U j) := by
  induction s using cons_induction with
  | empty =>
    rw [sum_empty,sum_empty]
    exact NormLE.zero p k
  | cons j s hj ih =>
    rw [sum_cons,sum_cons]
    exact lp_add hk (h j (mem_cons_self ..)) (ih fun i hi => h i (mem_cons_of_mem hi))

theorem layers_tail (hk : 2 ≤ k) (hd : 0 < d) (hf : Decays p k d D f) (n : ℕ) :
    NormLE p k (D*exp (-(d*n)))
      (summed p f - ∑ j ∈ range n, (Hilbert.tests p).expand (box j) (f j)) := by
  have h₂ : HasSum (fun l => (Hilbert.tests p).expand (box l) (f l)) (summed p f) :=
    Transport.summed_hasSum (k := 1) hd le_rfl (hf.mono (by omega) le_rfl le_rfl)
  have hD : 0 ≤ D := (tsum_nonneg fun _ =>
    mul_nonneg (Real.exp_pos _).le lpNorm_nonneg).trans hf.bound
  refine limit_moment (by positivity) (h₂.tendsto_sum_nat.sub_const _) ?_
  filter_upwards [eventually_ge_atTop n] with N hN
  let I := range N \ range n
  have he (j : ℕ) (_ : j ∈ I) :
      NormLE p k (layer_size p k f j) ((Hilbert.tests p).expand (box j) (f j)) :=
    ⟨Transport.expand_memLp ..,le_rfl⟩
  rw [← sum_sdiff_eq_sub (range_mono hN)]
  refine (norm_finset I (by omega : 1 ≤ k) he).mono ?_
  have ht := (hf.summable.sum_le_tsum I (fun _ _ =>
    mul_nonneg (Real.exp_pos _).le lpNorm_nonneg)).trans hf.bound
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ht (Real.exp_pos _).le)
  rw [sum_mul]
  refine sum_le_sum fun j hj => ?_
  have hn : n ≤ j := le_of_not_gt fun h => (mem_sdiff.mp hj).2 (mem_range.mpr h)
  rw [mul_right_comm,← Real.exp_add]
  rw [← sub_eq_add_neg]
  exact le_mul_of_one_le_left lpNorm_nonneg (Real.one_le_exp
    (sub_nonneg.mpr (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) hd.le)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
