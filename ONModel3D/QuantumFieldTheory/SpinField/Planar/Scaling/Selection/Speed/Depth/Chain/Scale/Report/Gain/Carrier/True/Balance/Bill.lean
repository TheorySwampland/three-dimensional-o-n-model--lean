module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.View
import Mathlib.Order.PiLex
import Mathlib.Tactic.Ring

/-! The log probability of the mixed record changes one letter at a time.
Using uniform reference masses makes the endpoint terms exact. -/

@[expose] public section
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

open Tier (mix mix_in mix_out earlier)
open Real (log)

private theorem scan (T : Finset Site) (H : Set Site → ℝ)
    (e : ∀ {S S' : Set Site}, (∀ i ∈ T, i ∈ S ↔ i ∈ S') → H S = H S') :
    H ∅ - H (T : Set Site) = ∑ v ∈ T, (H (earlier v) - H (insert v (earlier v))) := by
  suffices h : ∀ (n : ℕ) (U : Finset Site), U.card = n → U ⊆ T →
      (∀ v ∈ U, ∀ w ∈ T, toLex w < toLex v → w ∈ U) →
      H ∅ - H (U : Set Site) = ∑ v ∈ U, (H (earlier v) - H (insert v (earlier v))) from
    h _ T rfl subset_rfl fun _ _ w hw _ => hw
  intro n
  induction n with
  | zero =>
    intro U hU _ _
    rw [card_eq_zero.mp hU]
    simp
  | succ n ih =>
    intro U hU hUT hlow
    obtain ⟨v,hv,hmax⟩ := exists_max_image U (fun w => toLex w) (card_pos.mp (by omega))
    have hprev : ∀ i ∈ T, i ∈ earlier v ↔ i ∈ ((U.erase v : Finset Site) : Set Site) := by
      intro i hi
      constructor
      · intro h
        refine mem_coe.mpr (mem_erase.mpr ⟨fun he => ?_,hlow v hv i hi h⟩)
        rw [he] at h
        exact lt_irrefl _ (show toLex v < toLex v from h)
      · intro h
        obtain ⟨hne,hiU⟩ := mem_erase.mp (mem_coe.mp h)
        exact lt_of_le_of_ne (hmax i hiU) fun he => hne (toLex.injective he)
    have hnext : ∀ i ∈ T, i ∈ insert v (earlier v) ↔ i ∈ (U : Set Site) := by
      intro i hi
      rw [Set.mem_insert_iff,hprev i hi,mem_coe,mem_coe,mem_erase]
      constructor
      · rintro (rfl | h)
        · exact hv
        · exact h.2
      · intro h
        by_cases he : i = v
        · exact .inl he
        · exact .inr ⟨he,h⟩
    have h := ih (U.erase v) (by rw [card_erase_of_mem hv,hU]; rfl) ((erase_subset _ _).trans hUT)
      fun a ha w hw hlt => by
        obtain ⟨_,haU⟩ := mem_erase.mp ha
        refine mem_erase.mpr ⟨fun he => ?_,hlow a haU w hw hlt⟩
        rw [he] at hlt
        exact absurd (hmax a haU) (not_le.mpr hlt)
    rw [← add_sum_erase U _ hv,← h,e hprev,e hnext]
    ring

def content (ν : ProbabilityMeasure Ω) (P : Sensor F 0 L) (V : Finset Site) (x : ↥V → F) :=
  log ((field ν P V).mass x) + V.card * log (Fintype.card F)

theorem content_diff (ν : ProbabilityMeasure Ω) (P : Sensor F 0 L) (Q : Sensor F 0 L')
    (x : ↥V → F) : content ν P V x - content ν Q V x =
      logChange (field ν P V) (field ν Q V) x := by
  rw [content,content,add_sub_add_right_eq_sub,logChange,
    Real.log_div ((field ν P V).positive x).ne' ((field ν Q V).positive x).ne']

variable [Nonempty F] [Nonempty C] {R : Sensor C 0 L}

def bill (ν : ProbabilityMeasure Ω) (P : Sensor F 0 L) (R : Sensor C 0 L)
    (V : Finset Site) (v : Site) (x : ↥V → F × C) :=
  log ((field ν (mix P R (earlier v)) V).mass x) -
    log ((field ν (mix P R (insert v (earlier v))) V).mass x)

theorem bill_sum (ν : ProbabilityMeasure Ω) (P : Sensor F 0 L) (R : Sensor C 0 L)
    (x : ↥V → F × C) :
    ∑ v ∈ V, bill ν P R V v x =
      content ν R V (Prod.snd ∘ x) - content ν P V (Prod.fst ∘ x) := by
  let H := fun S => log ((field ν (mix P R S) V).mass x)
  have e {S S' : Set Site} (h : ∀ i ∈ V, i ∈ S ↔ i ∈ S') : H S = H S' := by
    refine congrArg log (integral_congr_ae (.of_forall fun σ => ?_))
    refine prod_congr rfl fun i _ => ?_
    by_cases hi : i.val ∈ S
    · rw [mix_in hi,mix_in ((h _ i.property).mp hi)]
    · rw [mix_out hi,mix_out (mt (h _ i.property).mpr hi)]
  have he : (field ν (mix P R ∅) V).mass x =
      (Fintype.card F:ℝ)⁻¹ ^ V.card * (field ν R V).mass (Prod.snd ∘ x) := by
    simp only [field,prob,mix_out (Set.notMem_empty _),prod_mul_distrib,prod_const,
      card_univ,Fintype.card_coe,integral_const_mul,Function.comp_apply]
  have hh : (field ν (mix P R (V : Set Site)) V).mass x =
      (field ν P V).mass (Prod.fst ∘ x) * (Fintype.card C:ℝ)⁻¹ ^ V.card := by
    have hi (σ : Ω) (i : ↥V) : ((mix P R (V : Set Site)).read σ i.val).mass (x i) =
        (P.read σ i.val).mass (x i).1 * (Fintype.card C:ℝ)⁻¹ := mix_in i.property σ (x i)
    simp only [field,prob,hi,prod_mul_distrib,prod_const,card_univ,Fintype.card_coe,
      integral_mul_const,Function.comp_apply]
  have hp : (Fintype.card F:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hr : (Fintype.card C:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  change (∑ v ∈ V, (H (earlier v) - H (insert v (earlier v)))) = _
  rw [← scan V H e]
  unfold H
  rw [he,hh,Real.log_mul (pow_ne_zero _ (inv_ne_zero hp)) ((field ν R V).positive _).ne',
    Real.log_mul ((field ν P V).positive _).ne' (pow_ne_zero _ (inv_ne_zero hr)),
    Real.log_pow,Real.log_pow,Real.log_inv,Real.log_inv,content,content]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
