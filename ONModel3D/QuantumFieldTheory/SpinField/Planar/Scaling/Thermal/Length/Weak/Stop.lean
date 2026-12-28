module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Stop.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump.Step

/-! Common stopping for the ordinary continuation of all selected field prefixes. The only spatial assumptions concern the initial zero-field table and its field cap. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open NonGaussian NonGaussian.Bridge Current.Twist.Row
open Critical (slidingConstant)
open scoped ENNReal

namespace Stop

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] {h β f : ℝ}
    (G : Bridge.Graph I E) (S : Finset I) (hh : 0 ≤ h)
    (P : Site → I) (p : I → Site) (a : I) (q : Option I → ℝ) {s t B n L : ℕ}

theorem total (hβ : β ∈ Set.Ioc 0 betaChi) (ht : 1 ≤ t) (hs : 6*t ≤ s)
    (hn : 1 ≤ n) (hL : 1 ≤ L) (hu : n*(8*t) ≤ s)
    (hB : 6 ≤ B) (hc : 54 * slidingConstant * Lower.expense ≤ B)
    (hb : B ≤ s) (hi : Jump.interior G P (q ∘ some) β B s)
    (hq : 0 ≤ q) (hv : 0 < q none) (hf : 0 ≤ f) (hf' : f ≤ level β s * Real.sqrt (q none))
    (hcap : ∀ i ∈ box (3*s), response (ghost G S hh) q (some (P i)) none ≤ f)
    (hfull : Jump.full G (q ∘ some) P β s) :
    Jump.Total G S hh P p a q β (Lower.portion B) s t n L := by
  classical
  have h₁ : 1 ≤ s := by omega
  have h₂ : 0 < Lower.portion B := Lower.portion_pos (by omega)
  have h₃ := Loss.damage_continuous (ghost G S hh) q (box (3*s)) (some ∘ P)
  have h₄ := Loss.damage_anti (ghost G S hh) q (box (3*s)) (some ∘ P)
  have he : (∑ v ∈ box (3*s), response G (q ∘ some) a (P v)) =
      ∑ v ∈ box (3*s), response (ghost G S hh) (erase*q) (some a) ((some ∘ P) v) :=
    Finset.sum_congr rfl fun v _ => (response_erase G S hh q a (P v)).symm
  rw [Jump.Total,he]
  refine draw_debit (ghost G S hh) (some ∘ P) q (erase*q) (some a) none (box (2*s))
    (Choose.weight s) (fun z => target p z (L*t)) (Choose.limit s t n) s t
    (ε := Jump.threshold β (Lower.portion B) s t)
    (mul_nonneg erase_nonneg hq) (Choose.weight_nonneg s)
    (Jump.toll_nonneg h₁ β (Lower.portion B) L t) h₃ h₄ ?_
  intro w r hr hr' hd y
  have hz : Choose.admitted p s t n L w ⊆ box (2*s) := Finset.filter_subset _ _
  exact Jump.stop_weight (ghost G S hh) r (some ∘ P) p w hβ ht hs hn hL hu h₂ hr
    (Jump.full_erased G S hh P hr hr' hfull)
    (Jump.clock_of_interior G S hh P hβ ht hs hB hc hb hi hq hv hf hf' hcap hr hr' hd hz) y

end Stop
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak
