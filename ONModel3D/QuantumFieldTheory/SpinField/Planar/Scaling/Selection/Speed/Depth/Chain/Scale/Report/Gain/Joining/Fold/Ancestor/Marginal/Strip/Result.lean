module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Strip.Order
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Strip.Tariff
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Ring.Bound
import Mathlib.Tactic.Positivity

/-! The actual logarithmic response at a single parent agrees with the inner potential surface modulo exterior terms, uniformly through all interpolation nodes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Strip

open Finset Reference UniqueCFT.Report
open Recovery.Layer.Band.Tree (combine)
open Recovery.Letter (Word)
open Chain.Scale.Report.Gain (ReadsOn)
open Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Carrier.Balance
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Update (Layers)
open Meet.Taylor (table)
open Real (exp)
open scoped Classical

variable {A I : Type} {m N n s r d k : ℕ} {u : Site} {M D B c δ : ℝ}

open Filter MeasureTheory NonGaussian
open Update.Ring (input Step)
open Node (term surface flow)
local notation "Ω" => SpinConfiguration 2

def count (n k : ℕ) := max 2 ((range (n+1)).sup fun i => input i k)

theorem count_two (n k : ℕ) : 2 ≤ count n k := le_max_left _ _

def gain (n : ℕ) := ((range (n+1)).card:ℝ) * ((nodes n).card * majorant n)

theorem gain_pos (n : ℕ) : 0 < gain n := by
  have h := majorant_pos n
  unfold gain nodes
  rw [card_range,card_range]
  positivity

set_option maxHeartbeats 800000 in
theorem result {ν : ProbabilityMeasure Ω} (hν : IsFreeBoundaryState betaChi ν)
    (m n k : ℕ) (hk : 0 < k) (hd : 0 < δ) :
    ∃ c > (0:ℝ), ∀ᶠ s : ℕ in atTop,
      ∀ {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
        {q z : Letters A} {K : Channel (width m) A} (hc : Meet.Mixing.Interior K)
        (hq : ∀ S x, 0 < entries q S x) (hz : ∀ S x, 0 < entries z S x)
        {H : ℕ → Layers A} {D : ℝ},
        Step ν hc q z (display hν).choose → 1 ≤ D →
        (∀ i ≤ n, Decays q (count n k) δ D (H i)) →
        ∀ {N : ℕ} {u : Site}, 8*s ≤ N → N ≤ 16*s → u ∈ box N →
        Discard (table z hz (box N)) k (gain n * D^(n+1) * exp (-(c*s)))
          (term hc hq H n N u - includeTest A s N u (surface hc hq H n s)) := by
  choose c hc hh using fun d => order hν m d k hk hd
  have ht : (range (n+1)).Nonempty := ⟨n,mem_range.mpr (by omega)⟩
  have hj (i : ℕ) (hi : i ∈ range (n+1)) : input i k ≤ count n k :=
    (le_sup (f := fun j => input j k) hi).trans (le_max_right _ _)
  obtain ⟨w,_,hw⟩ := exists_min_image _ c ht
  have h₂ := count_two n k
  refine ⟨c w,hc w,?_⟩
  filter_upwards [(eventually_all_finset (range (n+1))).mpr (fun d _ => hh d)]
    with s hs A _ _ _ _ q z K hi hp hz H D h hD hf N u h₀ h₁ hu
  have hD' := zero_lt_one.trans_le hD
  have hm := majorant_pos n
  simp only [term,surface,Update.Power.extract,map_sum,map_smul,← sum_sub_distrib,
    ← smul_sub]
  simp only [gain,mul_assoc]
  refine Discard.sum _ hk (by positivity) (fun d hdn => ?_)
  refine Discard.sum (nodes n) hk (by positivity) (fun i hi' => ?_)
  have ha : 0 < size n i * D := mul_pos (zero_lt_one.trans_le (size_one n _)) hD'
  have hb := flow_decays (by omega : 0 < count n k) hD hf i
  have hg := hs d hdn hi hp hz h ha (hb.mono (hj d hdn) le_rfl le_rfl) h₀ h₁ hu
  apply (hg.smul (Update.Power.weight ((n+1)^2) (n+1) i)).mono
  rw [← mul_assoc (majorant n)]
  exact bound hD (mem_range_succ_iff.mp hdn) hi' (Real.exp_pos _).le
    (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (hw d hdn) (Nat.cast_nonneg _))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Strip
end
