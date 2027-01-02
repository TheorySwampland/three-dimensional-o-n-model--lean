module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Far.Bound
import Mathlib.Tactic.Positivity

/-! Use one input moment, one spatial margin and one decay rate for all covariance coefficients through the requested order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Far

open Finset Reference UniqueCFT.Report
open Actual.Update
open Actual.Update.Ring
open Recovery.Layer.Band.Tree (combine extract le_combine)
open Recovery.Letter (Word)
open Critical.Cut (box_subset)
open Chain.Scale.Report.Gain (ReadsOn)
open Chain.Scale.Report.Gain.Carrier (Decays energy)
open Chain.Scale.Report.Gain.Carrier.Balance
open Meet.Reading.Orbit.Insertion (Degree)
open Real (exp)
open scoped Classical

open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Taylor (table kernel)
open PowerSeries (coeff)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Filter NonGaussian MeasureTheory

variable {A U : Type} {m N n r d s k : ℕ} {P : Precision} {δ D c C ρ : ℝ}
    {H : Layers A} {G : Word A (combine N m) → ℝ} {f : Word A n → ℝ}

open Potential.Posterior (norm_scale norm_sum)
open Actual.Reverse (normAt)
open Potential.Variation (connected response_scale)
open Actual.Update.Power (extensive)
open Meet.Correction (response_smul)

variable [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q z : Letters A} {K : Channel (width m) A}
    (hc : Meet.Mixing.Interior K) (hq : ∀ S x, 0 < entries q S x)
    (hz : ∀ S x, 0 < entries z S x)

def order (j k : ℕ) := max 2 ((range (j+1)).sup fun d => input (d+1) k)

def margin (j : ℕ) := (range (j+1)).sup fun d => Actual.Update.Ring.span (d+1)

def price (j : ℕ) := (∑ d ∈ range (j+1), factor d) + 1

theorem price_pos (j : ℕ) : 0 < price j :=
  add_pos_of_nonneg_of_pos (sum_nonneg fun _ _ => factor_nonneg _) one_pos

theorem order_two (j k : ℕ) : 2 ≤ order j k := le_max_left ..

set_option maxHeartbeats 1200000 in
theorem common_wide (B₀ : ℕ) {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) (m j k : ℕ) (hk : 0 < k) (hd : 0 < δ) :
    ∃ ρ > (0:ℝ), ∀ᶠ s : ℕ in atTop,
    ∀ {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
      {q z : Letters A} {K : Channel (width m) A} (hc : Meet.Mixing.Interior K)
      (hq : ∀ S x, 0 < entries q S x) (_hz : ∀ S x, 0 < entries z S x)
      {H : Layers A} {D E : ℝ},
      Step ν hc q z (display hν).choose → 1 ≤ D → 0 < E → Decays q (order j k) δ D H →
      ∀ {N n : ℕ}, s ≤ N → N ≤ B₀*s → ∀ hn : n ≤ N, margin j*n ≤ s →
      ∀ {G : Word A (combine N m) → ℝ} {f : Word A n → ℝ}, Away m N s G →
      normAt q (order j k) G ≤ D → normAt q (order j k) f ≤ E → ∀ d ≤ j,
      normAt z k (slot hc hq N d (energy H (combine N m)) G
        (f ∘ extract (hn.trans (le_combine ..)))) ≤ price j * (D^(j+1)*E*exp (-(ρ*s))) := by
  choose ρ hρ h using fun d => single_wide B₀ hν m d k hk hd
  obtain ⟨t,_,ht⟩ := exists_min_image (range (j+1)) ρ ⟨0,mem_range.mpr (Nat.zero_lt_succ _)⟩
  refine ⟨ρ t,hρ t,?_⟩
  filter_upwards [(eventually_all_finset (range (j+1))).mpr (fun d _ => h d)]
    with s hs A _ _ _ _ p q K hi hp hq H D E ht' hD hE hH N n hl hN hn hr G f hg hG hf d hdj
  have hmem := mem_range_succ_iff.mpr hdj
  have hi' : input (d+1) k ≤ order j k :=
    (le_sup (f := fun a => input (a+1) k) hmem).trans (le_max_right ..)
  have hsmall : n ≤ Actual.Update.Ring.start (d+1) s := by
    rw [Actual.Update.Ring.start,Nat.le_div_iff_mul_le (Actual.Update.Ring.span_pos _),mul_comm]
    exact (Nat.mul_le_mul_right n (le_sup (f := fun a => Actual.Update.Ring.span (a+1)) hmem)).trans hr
  have hh := hs d hmem hi hp hq ht' (zero_lt_one.trans_le hD) hE (hH.mono hi' le_rfl le_rfl)
    hl hN hn hsmall hg ((Actual.Reverse.normAt_mono p hi' G).trans hG)
    ((Actual.Reverse.normAt_mono p hi' f).trans hf)
  have hc : factor d ≤ price j :=
    (single_le_sum (f := factor) (fun a _ => factor_nonneg a) hmem).trans
      (le_add_of_nonneg_right zero_le_one)
  have hD' := zero_lt_one.trans_le hD
  exact hh.trans (mul_le_mul hc (mul_le_mul
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hD (Nat.succ_le_succ hdj)) hE.le)
    (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (ht d hmem) (Nat.cast_nonneg _))))
    (Real.exp_pos _).le (by positivity)) (by positivity) (price_pos _).le)

theorem common {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) (m j k : ℕ) (hk : 0 < k) (hd : 0 < δ) :
    ∃ ρ > (0:ℝ), ∀ᶠ s : ℕ in atTop,
    ∀ {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
      {q z : Letters A} {K : Channel (width m) A} (hc : Meet.Mixing.Interior K)
      (hq : ∀ S x, 0 < entries q S x) (_hz : ∀ S x, 0 < entries z S x)
      {H : Layers A} {D E : ℝ},
      Step ν hc q z (display hν).choose → 1 ≤ D → 0 < E → Decays q (order j k) δ D H →
      ∀ {N n : ℕ}, s ≤ N → N ≤ 16*s → ∀ hn : n ≤ N, margin j*n ≤ s →
      ∀ {G : Word A (combine N m) → ℝ} {f : Word A n → ℝ}, Away m N s G →
      normAt q (order j k) G ≤ D → normAt q (order j k) f ≤ E → ∀ d ≤ j,
      normAt z k (slot hc hq N d (energy H (combine N m)) G
        (f ∘ extract (hn.trans (le_combine ..)))) ≤ price j * (D^(j+1)*E*exp (-(ρ*s))) :=
  common_wide 16 hν m j k hk hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Far
end
