module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Drift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A one-letter exchange has a uniform bound even on a region with holes. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset UniqueCFT.Report MeasureTheory StatisticalMechanics Reference
open Recovery.Letter (Sensor Word)
open Tier (Route coarse duo)
open Meet.Prefix (collect)
open Meet.Taylor (logChange)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {X W F C B : Type} [Fintype X] [Fintype W] [Fintype F] [Fintype C] [Fintype B]
    {L L' : ℕ} {P : Sensor F 0 L} {Q : Sensor F 0 L'} {D : Sensor X 0 L} {D' : Sensor X 0 L'}
    {a : X → F} {c : X → C} {b : X → B} {K : F → Law C} {T : C → B → ℝ}
    {ν : ProbabilityMeasure Ω} {V : Finset Site}

open Tier (Masks Stair earlier)
open Recovery.Letter.Restart (Repeated)
variable {κ δ : ℝ} {n k : ℕ}

open Tier (mix mix_in mix_out)
open Real (log)

private theorem coin_floor [Nonempty F] (h : Floor P κ) (σ : Ω) :
    κ ≤ (Fintype.card F:ℝ)⁻¹ := by
  have hc : 0 < (Fintype.card F:ℝ) := by exact_mod_cast Fintype.card_pos
  rw [← one_div,le_div_iff₀ hc]
  calc
    _ = ∑ _ : F, κ := by rw [sum_const,card_univ,nsmul_eq_mul,mul_comm]
    _ ≤ ∑ f, (P.read σ 0).mass f := sum_le_sum fun f _ => h σ 0 f
    _ = 1 := (P.read σ 0).total

theorem mixed_floor [Nonempty F] [Nonempty C] {R : Sensor C 0 L}
    (hκ : 0 < κ) (hP : Floor P κ) (hR : Floor R κ) (S : Set Site) :
    Floor (mix P R S) (κ^2) := by
  intro σ i a
  rw [sq]
  by_cases hi : i ∈ S
  · rw [mix_in hi]
    exact mul_le_mul (hP σ i a.1) (coin_floor hR σ) hκ.le ((P.read σ i).positive _).le
  rw [mix_out hi]
  exact mul_le_mul (coin_floor hP σ) (hR σ i a.2) hκ.le (hκ.le.trans (coin_floor hP σ))

private theorem change_site {R : Sensor F 0 L} (hκ : 0 < κ) (hκ' : κ ≤ 1)
    (hR : Floor R κ) (v : Site) (e : ∀ σ i, i ≠ v → ∀ a, (P.read σ i).mass a = (R.read σ i).mass a)
    (ν : ProbabilityMeasure Ω) (x : ↥V → F) :
    κ * (field ν P V).mass x ≤ (field ν R V).mass x := by
  simp only [field,← integral_const_mul]
  refine integral_mono ((prob_integrable ν P x).const_mul κ) (prob_integrable ν R x) fun σ => ?_
  change κ * prob P x σ ≤ prob R x σ
  unfold prob
  by_cases hv : v ∈ V
  · let j : ↥V := ⟨v,hv⟩
    rw [← mul_prod_erase univ _ (mem_univ j),← mul_prod_erase univ
      (fun i => (R.read σ i.val).mass (x i)) (mem_univ j),← mul_assoc]
    have ht := prod_congr (rfl : univ.erase j = _) fun i hi =>
      e σ i.val (fun he => (mem_erase.mp hi).1 (Subtype.ext he)) (x i)
    rw [ht]
    refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun i _ => ((R.read σ i.val).positive _).le)
    exact (mul_le_of_le_one_right hκ.le ((P.read σ _).le_one _)).trans (hR σ _ _)
  · rw [prod_congr rfl fun i _ => e σ i.val (fun he => hv (he ▸ i.property : v ∈ V)) (x i)]
    exact mul_le_of_le_one_left (prob_pos R x σ).le hκ'

theorem bill_bound [Nonempty F] [Nonempty C] {R : Sensor C 0 L}
    (hκ : 0 < κ) (hκ' : κ ≤ 1) (hP : Floor P κ) (hR : Floor R κ)
    (ν : ProbabilityMeasure Ω) (v : Site) (x : ↥V → F × C) :
    |bill ν P R V v x| ≤ 2*|log κ| := by
  let A := mix P R (earlier v)
  let E := mix P R (insert v (earlier v))
  have he (σ i) (hi : i ≠ v) (z : F × C) : (A.read σ i).mass z = (E.read σ i).mass z := by
    unfold A E
    by_cases hs : i ∈ earlier v
    · rw [mix_in hs,mix_in (Set.mem_insert_of_mem _ hs)]
    · rw [mix_out hs,mix_out (by simp [hi,hs])]
  have hl := pow_pos hκ 2
  have hu := pow_le_one₀ (n := 2) hκ.le hκ'
  have ha := (field ν A V).positive x
  have hb := (field ν E V).positive x
  have h₁ := Real.log_le_log (mul_pos hl ha)
    (change_site hl hu (mixed_floor hκ hP hR _) v he ν x)
  have h₂ := Real.log_le_log (mul_pos hl hb)
    (change_site hl hu (mixed_floor hκ hP hR _) v (fun σ i hi z => (he σ i hi z).symm) ν x)
  rw [Real.log_mul hl.ne' ha.ne',Real.log_pow] at h₁
  rw [Real.log_mul hl.ne' hb.ne',Real.log_pow] at h₂
  push_cast at h₁ h₂
  rw [abs_of_nonpos (Real.log_nonpos hκ.le hκ')]
  change |log ((field ν A V).mass x) - log ((field ν E V).mass x)| ≤ _
  exact abs_le.mpr ⟨by linarith only [h₂],by linarith only [h₁]⟩

variable {f g : Payment X}

theorem Item.bound (h : Item ν D D' b κ δ f g) (hκ : 0 < κ) (hκ' : κ ≤ 1)
    (v : Site) (x : ↥V → X) : |f V v x| ≤ 2*|log κ| := by
  cases h with
  | mk _ _ _ hp _ => exact bill_bound hκ hκ' hp.fine hp.rough ν v _

theorem Total.bound (h : Total ν D D' b κ δ n f g) (hκ : 0 < κ) (hκ' : κ ≤ 1)
    (v : Site) (x : ↥V → X) : |f V v x| ≤ n*(2*|log κ|) := by
  obtain ⟨u,w,h,rfl,_⟩ := h
  rw [payment_sum]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j _ => (h j).bound hκ hκ' v x).trans ?_)
  simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
