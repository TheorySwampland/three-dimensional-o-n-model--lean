module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Insert.Shared
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Inserting one or two distinguished ordinary moments into the product estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Insert

open Finset

open Function

variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Zero α] {s t : Finset ι} {i j : ι}
  {U : ι → Finset α} {q : ι → α → ℝ} {z : ι → α} {F G : (ι → α) → ℝ}

variable {R : Rule ι α} {b r : ℝ}

variable {κ : Type} [DecidableEq κ] {T : Finset κ} {J : κ → Finset ι}
  {X : κ → (ι → α) → ℝ} {H : κ → ℝ} {a c : κ}

def price (R : Rule ι α) (s : Finset ι) : ℝ := ∏ i ∈ s, R.fee i * R.gain i

omit [Fintype ι] [DecidableEq ι] [Zero α] in
theorem price_nonneg (R : Rule ι α) (s : Finset ι) : 0 ≤ price R s :=
  prod_nonneg fun i _ => mul_nonneg (zero_le_one.trans (R.one i)) (R.nonneg i)

/-- A uniform product estimate over all ordinary moments with the given incidences. -/
def Bound (R : Rule ι α) (s : Finset ι) (z : ι → α) (T : Finset κ) (J : κ → Finset ι) : Prop :=
  ∀ (X : κ → (ι → α) → ℝ) (H : κ → ℝ), (∀ c ∈ T, Probe R s (J c) (H c) (X c)) →
    |integral R.nodes R.weight s z (fun y => ∏ c ∈ T, X c y)| ≤ price R s * ∏ c ∈ T, H c

theorem Bound.adjoin (h : Bound R s z (insert a T) J) (ha : a ∉ T)
    (hF : Probe R s (J a) b F) (hX : ∀ c ∈ T, Probe R s (J c) (H c) (X c)) :
    |integral R.nodes R.weight s z (fun y => F y * ∏ c ∈ T, X c y)| ≤
      price R s * (b * ∏ c ∈ T, H c) := by
  have h₁ : ∀ c ∈ insert a T, Probe R s (J c) (update H a b c) (update X a F c) := by
    intro c hc
    by_cases he : c = a
    · simpa only [he, update_self] using hF
    rw [update_of_ne he, update_of_ne he]
    exact hX c ((mem_insert.1 hc).resolve_left he)
  have h₂ (y) : ∏ c ∈ insert a T, update X a F c y = F y * ∏ c ∈ T, X c y := by
    rw [prod_insert ha, update_self]
    exact congrArg _ (prod_congr rfl fun c hc => by rw [update_of_ne (ne_of_mem_of_not_mem hc ha)])
  have h₃ : ∏ c ∈ insert a T, update H a b c = b * ∏ c ∈ T, H c := by
    rw [prod_insert ha, update_self]
    exact congrArg _ (prod_congr rfl fun c hc => update_of_ne (ne_of_mem_of_not_mem hc ha) ..)
  simpa only [h₂,h₃] using h _ _ h₁

theorem Bound.two (h : Bound R s z (insert a (insert c T)) J) (ha : a ∉ insert c T) (hc : c ∉ T)
    (hF : Probe R s (J a) b F) (hG : Probe R s (J c) r G)
    (hX : ∀ d ∈ T, Probe R s (J d) (H d) (X d)) :
    |integral R.nodes R.weight s z (fun y => F y * G y * ∏ d ∈ T, X d y)| ≤
      price R s * (b * (r * ∏ d ∈ T, H d)) := by
  have h₁ : ∀ d ∈ insert c T, Probe R s (J d) (update H c r d) (update X c G d) := by
    intro d hd
    by_cases he : d = c
    · simpa only [he, update_self] using hG
    rw [update_of_ne he, update_of_ne he]
    exact hX d ((mem_insert.1 hd).resolve_left he)
  have h₂ (y) : ∏ d ∈ insert c T, update X c G d y = G y * ∏ d ∈ T, X d y := by
    rw [prod_insert hc, update_self]
    exact congrArg _ (prod_congr rfl fun d hd => by rw [update_of_ne (ne_of_mem_of_not_mem hd hc)])
  have h₃ : ∏ d ∈ insert c T, update H c r d = r * ∏ d ∈ T, H d := by
    rw [prod_insert hc, update_self]
    exact congrArg _ (prod_congr rfl fun d hd => update_of_ne (ne_of_mem_of_not_mem hd hc) ..)
  simpa only [h₂,h₃,mul_assoc] using h.adjoin ha hF h₁

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Insert
end
