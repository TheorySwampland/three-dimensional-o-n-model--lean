module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Flux
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Corner combinations with signed start boxes and arbitrary far ends
in a common range. The change of the far ends costs moments of order one,
also when some ends of the start box are in reversed order. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

open Finset Function MeasureTheory StatisticalMechanics NonGaussian
open scoped Classical
local notation "Ω" => SpinConfiguration 2

theorem wedge_flip (e : Fin 3 → Bool) (l r t : Site) (j : Fin 3) (σ : Ω) :
    wedge e l r t σ = -wedge e (update l j (r j)) (update r j (l j)) t σ := by
  rw [wedge_axis e l r t j,wedge_axis e (update l j (r j)) (update r j (l j)) t j,← sum_neg_distrib]
  refine sum_congr rfl fun h _ => ?_
  have hu (x : ℤ) : update (ends e h (update l j (r j)) (update r j (l j))) j x =
      update (ends e h l r) j x := by
    funext i
    by_cases hi : i = j
    · subst i
      simp
    · simp [ends,update_of_ne hi]
  simp only [hu,update_self]
  ring

private theorem sort_one (e : Fin 3 → Bool) (l r : Site) (j : Fin 3) : ∃ ε : ℝ, |ε| = 1 ∧
    ∀ (t : Site) (σ : Ω), wedge e l r t σ =
      ε*wedge e (update l j (min (l j) (r j))) (update r j (max (l j) (r j))) t σ := by
  rcases le_total (l j) (r j) with h | h
  · refine ⟨1,abs_one,fun t σ => ?_⟩
    rw [min_eq_left h,max_eq_right h,update_eq_self,update_eq_self,one_mul]
  · refine ⟨-1,by simp,fun t σ => ?_⟩
    rw [min_eq_right h,max_eq_left h,neg_one_mul]
    exact wedge_flip e l r t j σ

theorem wedge_sort (e : Fin 3 → Bool) (l r : Site) : ∃ ε : ℝ, |ε| = 1 ∧
    ∀ (t : Site) (σ : Ω), wedge e l r t σ = ε*wedge e (l ⊓ r) (l ⊔ r) t σ := by
  obtain ⟨ε₀,h₀,e₀⟩ := sort_one e l r 0
  let l₁ := update l 0 (min (l 0) (r 0))
  let r₁ := update r 0 (max (l 0) (r 0))
  obtain ⟨ε₁,h₁,e₁⟩ := sort_one e l₁ r₁ 1
  let l₂ := update l₁ 1 (min (l₁ 1) (r₁ 1))
  let r₂ := update r₁ 1 (max (l₁ 1) (r₁ 1))
  obtain ⟨ε₂,h₂,e₂⟩ := sort_one e l₂ r₂ 2
  have hl : update l₂ 2 (min (l₂ 2) (r₂ 2)) = l ⊓ r := by
    funext i
    fin_cases i <;> simp [l₂,l₁,r₂,r₁]
  have hr : update r₂ 2 (max (l₂ 2) (r₂ 2)) = l ⊔ r := by
    funext i
    fin_cases i <;> simp [l₂,l₁,r₂,r₁]
  refine ⟨ε₀*ε₁*ε₂,by rw [abs_mul,abs_mul,h₀,h₁,h₂]; norm_num,fun t σ => ?_⟩
  rw [e₀,e₁,e₂,hl,hr]
  ring

/-- Far ends in a common range outside the boxes of size A*s. -/
@[expose] def Out (e : Fin 3 → Bool) (A B s : ℕ) (t : Site) : Prop :=
  ∀ j, if e j then ((A+1)*s:ℤ) ≤ t j ∧ t j ≤ B*s else -(B*s:ℤ) ≤ t j ∧ t j ≤ -((A+1)*s:ℤ)

/-- All coordinates are at most A*s. -/
@[expose] def Near (A s : ℕ) (x : Site) : Prop := ∀ j, -(A*s:ℤ) ≤ x j ∧ x j ≤ A*s

variable {ν : ProbabilityMeasure Ω}

theorem tame_out (hν : IsFreeBoundaryState betaChi ν) (A B : ℕ) : ∃ C : ℕ → ℝ, (∀ k, 0 ≤ C k) ∧
    ∀ (e : Fin 3 → Bool) (s : ℕ) (l r t t' : Site), 2 ≤ s → Near A s l → Near A s r →
      Out e A B s t → Out e A B s t' →
      Tame ν.toMeasure C fun σ => wedge e l r t σ - wedge e l r t' σ := by
  obtain ⟨C,hC,hx⟩ := tame_beyond hν (A+B)
  refine ⟨C,hC,fun e s l r t t' hs hl hr ht ht' => ?_⟩
  obtain ⟨ε,hε,he⟩ := wedge_sort e l r
  have hb (t : Site) (ht : Out e A B s t) : Beyond e (l ⊓ r) (l ⊔ r) t s ((A+B)*s : ℕ) := by
    intro j
    have h₁ := hl j
    have h₂ := hr j
    have h₃ := ht j
    have h₄ : ((A+1)*s:ℤ) = A*s+s := by ring
    have h₅ : (((A+B)*s : ℕ):ℤ) = A*s+B*s := by push_cast; ring
    rw [h₄] at h₃
    rw [h₅,Pi.inf_apply,Pi.sup_apply]
    refine ⟨inf_le_sup,?_⟩
    have h₆ : -(A*s:ℤ) ≤ l j ⊓ r j := le_inf h₁.1 h₂.1
    have h₇ : l j ⊔ r j ≤ A*s := sup_le h₁.2 h₂.2
    split_ifs at h₃ ⊢ <;> constructor <;> linarith only [h₃.1,h₃.2,h₆,h₇]
  have h := (hx e (l ⊓ r) (l ⊔ r) t t' s ((A+B)*s) hs le_rfl (hb t ht) (hb t' ht')).mul ε
  simp only [hε,one_mul] at h
  convert h using 2 with σ
  rw [he,he]
  ring

/-- Cells whose ends are the values of one function on each axis. -/
theorem wedge_cells (e : Fin 3 → Bool) (φ : Fin 3 → ℤ → ℤ) (t : Site) {a b : Site}
    (hab : ∀ j, a j ≤ b j + 1) (σ : Ω) :
    ∑ u ∈ cells a b, wedge e (fun j => φ j (u j)) (fun j => φ j (u j + 1)) t σ =
      wedge e (fun j => φ j (a j)) (fun j => φ j (b j + 1)) t σ := by
  refine grid_sum (β := fun l r => wedge e (fun j => φ j (l j)) (fun j => φ j (r j)) t σ)
    (fun l r j x => ?_) a b hab
  have hu (y : Site) : (fun i => φ i (update y j x i)) = update (fun i => φ i (y i)) j (φ j x) := by
    funext i
    by_cases hi : i = j
    · subst i
      simp
    · simp [update_of_ne hi]
  rw [hu,hu]
  exact wedge_split ..

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
end
