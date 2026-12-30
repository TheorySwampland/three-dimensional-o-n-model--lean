module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Account
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Disclosure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An alphabet floor gives a bound linear in the volume for all log
probabilities in the history, including arbitrary masks and subregions. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset UniqueCFT.Report Reference StatisticalMechanics
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (combine group)
open Tier (Route)
open Meet.Taylor (table)
open Real (log)
open scoped Classical

variable {F C A : Type} [Fintype F] [Fintype C] [Fintype A] {V : Finset Site}

open MeasureTheory

variable {U : Type} [Fintype U]

variable {κ M : ℝ}

theorem restricted_interval (p : Law (↥V → F)) (K : F → Law C)
    (hκ : 0 < κ) (hk : κ ≤ 1) (hK : ∀ f c, κ ≤ (K f).mass c)
    (x : ↥V → F) (z : ↥V → C) (W S : Finset Site) :
    p.mass x * κ^V.card ≤ restrictedMass p K x z W S ∧ restrictedMass p K x z W S ≤ 1 := by
  let t := univ.filter fun i : ↥V => i.val ∈ W
  let R (w : ↥V → F) (i : ↥V) :=
    if i.val ∈ S then (if w i = x i then (1:ℝ) else 0) else (K (w i)).mass (z i)
  have hr (w i) : 0 ≤ R w i := by
    unfold R
    split
    · split <;> simp
    exact ((K _).positive _).le
  change p.mass x * κ^V.card ≤ p.mean (fun w => ∏ i ∈ t, R w i) ∧
    p.mean (fun w => ∏ i ∈ t, R w i) ≤ 1
  constructor
  · have ht : t.card ≤ V.card := (card_le_univ _).trans_eq (Fintype.card_coe V)
    have hl : κ^V.card ≤ ∏ i ∈ t, R x i := by
      refine (pow_le_pow_of_le_one hκ.le hk ht).trans ?_
      rw [← prod_const]
      refine prod_le_prod₀ (fun _ _ => hκ.le) fun i _ => ?_
      unfold R
      split
      · simpa using hk
      exact hK _ _
    refine (mul_le_mul_of_nonneg_left hl (p.positive _).le).trans ?_
    exact single_le_sum (f := fun w => p.mass w * ∏ i ∈ t, R w i)
      (fun w _ => mul_nonneg (p.positive _).le (prod_nonneg fun i _ => hr w i)) (mem_univ x)
  · refine p.mean_le fun w => prod_le_one₀ (fun i _ => hr w i) fun i _ => ?_
    unfold R
    split
    · split <;> simp
    exact (K _).le_one _

theorem stage_bound [Nonempty F] [Nonempty C] (K : F → Law C) :
    ∃ L > (0:ℝ), ∀ {V : Finset Site} {M : ℝ} {p : Law (↥V → F)},
      0 ≤ M → (∀ x, |log (p.mass x)| ≤ M) →
      (∀ x W S, |page K V p x W S| ≤ L*(M+V.card)) ∧
        ∀ z, |log ((p.bind (batch K)).mass z)| + V.card ≤ L*(M+V.card) := by
  obtain ⟨κ,hκ,hK⟩ := Tier.kernel_floor K
  let f := Classical.arbitrary F
  let c := Classical.arbitrary C
  have hk := (hK f c).trans ((K f).le_one c)
  refine ⟨1+|log κ|,by positivity,?_⟩
  intro V M p hM hp
  have he (x : ↥V → F) (z : ↥V → C) (W S : Finset Site) :
      |log (restrictedMass p K x z W S)| + V.card ≤ (1+|log κ|)*(M+V.card) := by
    obtain ⟨hl,hu⟩ := restricted_interval p K hκ hk hK x z W S
    have hz := mul_pos (p.positive x) (pow_pos hκ V.card)
    have hi := Real.log_le_log hz hl
    rw [Real.log_mul (p.positive _).ne' (pow_pos hκ _).ne',Real.log_pow] at hi
    rw [abs_of_nonpos (Real.log_nonpos (hz.le.trans hl) hu)]
    have hneg := mul_le_mul_of_nonneg_left (neg_le_abs (log κ)) (Nat.cast_nonneg (α := ℝ) V.card)
    linarith only [hi,hneg,(neg_le_abs _).trans (hp x),mul_nonneg hM (abs_nonneg (log κ))]
  refine ⟨fun x W S => (le_add_of_nonneg_right (Nat.cast_nonneg V.card)).trans (he _ _ W S),fun z => ?_⟩
  have hm := he (fun _ => f) z V ∅
  rwa [restrictedMass_all,mixed_empty] at hm

variable [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty F] [MeasurableSpace F] [MeasurableSingletonClass F]
    [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {K : F → Law U} {b : U → A} {r : Route A F} {G : Book F U}

theorem Track.bound (t : Track A r K b G) :
    ∃ L > (0:ℝ), ∀ {V : Finset Site} {M : ℝ} {p : Law (↥V → F)},
      0 ≤ M → (∀ x, |log (p.mass x)| ≤ M) → ∀ x W S, |G V p x W S| ≤ L*(M+V.card) := by
  induction t with
  | last K =>
    obtain ⟨L,hL,he⟩ := stage_bound K
    exact ⟨L,hL,fun hM hp => (he hM hp).1⟩
  | @next F C U _ _ _ _ _ _ _ _ _ _ _ _ J r K b G _ ih =>
    obtain ⟨L,hL,he⟩ := stage_bound J
    obtain ⟨R,hR,ih⟩ := ih
    refine ⟨L+R*(L+1),by positivity,?_⟩
    intro V M p hM hp x W S
    obtain ⟨h₁,h₂⟩ := he hM hp
    have ht (z) := (le_add_of_nonneg_right (Nat.cast_nonneg V.card)).trans (h₂ z)
    have hx := ih (by positivity) ht (Prod.snd ∘ x) W S
    rw [prepend,Pi.add_apply]
    refine (abs_add_le _ _).trans ((add_le_add (h₁ _ _ _) hx).trans ?_)
    rw [add_mul,mul_assoc,add_mul,one_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (le_add_of_nonneg_left hM)) hR.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
