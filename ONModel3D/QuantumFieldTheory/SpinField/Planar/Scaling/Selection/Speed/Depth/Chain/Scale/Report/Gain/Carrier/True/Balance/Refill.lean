module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Excision
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Payment
import Mathlib.Tactic.Positivity

/-! The discrepancy estimate for a mixed sensor bounds the cost of
exterior observations on the original pair of consecutive records. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset UniqueCFT.Report MeasureTheory StatisticalMechanics Reference
open Recovery.Letter (Sensor Word)
open Tier (Route coarse duo mix mix_in mix_out)
open Meet.Reading (project)
open Real (log exp)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {F C : Type} [Fintype F] [Fintype C] {L : ℕ} {P : Sensor F 0 L} {K : F → Law C}
    {ν : ProbabilityMeasure Ω} {S W V U : Finset Site}

variable {I : Finset Site} [Nonempty F] [Nonempty C] [MeasurableSpace F] [MeasurableSingletonClass F]
    [MeasurableSpace C] [MeasurableSingletonClass C]

open Meet.Taylor (loss table)
open Meet.Reading (positive)

variable {N : ℕ} {κ δ : ℝ}

omit [MeasurableSpace F] [MeasurableSingletonClass F] in
private theorem coin_lower (h : Floor P κ) : κ ≤ (Fintype.card F:ℝ)⁻¹ := by
  rw [← one_div,le_div_iff₀ (by positivity)]
  let σ : Ω := Stress.Fixed.exterior 0
  calc
    κ*Fintype.card F = ∑ _ : F, κ := by rw [sum_const,card_univ,nsmul_eq_mul,mul_comm]
    _ ≤ ∑ a, (P.read σ 0).mass a := sum_le_sum fun a _ => h σ 0 a
    _ = 1 := (P.read σ 0).total

theorem Regular.lower (h : Regular P K κ δ) (hκ : 0 < κ) (ν : ProbabilityMeasure Ω)
    (S : Finset Site) : Lower (mixedLaw ν P K S) (κ^2) := by
  refine Reference.Sensor.lower _ ν (sq_nonneg _) fun σ i x => ?_
  change κ^2 ≤ ((mix P (coarse P K) S).read σ i).mass x
  rw [sq]
  by_cases hi : i ∈ S
  · rw [mix_in (mem_coe.mpr hi)]
    exact mul_le_mul (h.fine σ i _) (coin_lower h.rough) hκ.le ((P.read σ i).positive _).le
  rw [mix_out (show i ∉ (S : Set Site) from hi)]
  exact mul_le_mul (coin_lower h.fine) (h.rough σ i _) hκ.le (by positivity)

omit [MeasurableSpace F] [MeasurableSingletonClass F] [MeasurableSpace C] [MeasurableSingletonClass C] in
theorem usable (ν : ProbabilityMeasure Ω) (P : Sensor F 0 L) (K : F → Law C) (S : Finset Site)
    (f : Word (F × C) N → ℝ)
    (h : ∀ x y, (∀ i : ↥(box N), (i.val ∈ S → (x i).1 = (y i).1) ∧
      (i.val ∉ S → (x i).2 = (y i).2)) → f x = f y) :
    (field ν (duo P K) (box N)).mean f ≤ (field ν (mix P (coarse P K) S) (box N)).mean f := by
  calc
    _ ≤ (field ν (duo P K) (box N)).mean (Tier.refill S f) :=
      Law.mean_mono _ fun x => Tier.refill_bound fun y hy => (h x y hy).le
    _ = _ := by
      rw [field_average,field_average]
      exact integral_congr_ae (.of_forall fun σ => Tier.refill_mean f σ)

theorem part_bound (h : Regular P K κ δ) (hκ : 0 < κ) (ν : ProbabilityMeasure Ω)
    (hi : I ⊆ W) (hw : W ⊆ U) (hu : U ⊆ box N) (S : Finset Site) :
    (field ν (duo P K) (box N)).mean (fun x =>
      |part (page K (box N) (field ν P (box N)) x) U I S -
        part (page K (box N) (field ν P (box N)) x) W I S|) ≤
    loss (κ^2) I * discrepancy (mixedLaw ν P K S) (hw.trans hu) I := by
  refine le_trans (usable ν P K S _ (fun x y e => ?_)) ?_
  · simp only [part,page_used (S := S) e K (field ν P (box N))]
  let Q := mix P (coarse P K) S
  have hl := h.lower hκ ν S
  have hk := pow_pos hκ 2
  have he : field ν Q U = table (mixedLaw ν P K S) (positive hl hk) U := by
    ext x
    exact field_entries ν Q x
  have ht := density_moment hk hl hw hi (k := 1) (by decide)
  have hr := discard (mixedLaw ν P K S) hi hw hu
  simp only [pow_one,← he] at ht
  let f := fun y : ↥U → F × C =>
    |log (inside (mixedLaw ν P K S) U I y) - log (inside (mixedLaw ν P K S) W I (project hw y))|
  simp only [part_diff ν P K hi hw hu]
  exact ((image_part ν Q hu).mean f).trans_le (ht.trans
    (mul_le_mul_of_nonneg_left hr (Meet.Taylor.loss_nonneg ..)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
