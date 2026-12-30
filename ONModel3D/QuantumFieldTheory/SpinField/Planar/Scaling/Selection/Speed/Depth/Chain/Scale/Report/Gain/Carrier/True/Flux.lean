module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Slack
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The start cell of a corner combination can be moved by any number of
lattice steps, at the cost of translation differences by one cell and
of moments of order one. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

open Finset Function MeasureTheory StatisticalMechanics NonGaussian
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω}

theorem supported_wedge {e : Fin 3 → Bool} {l r t : Site} {R : ℕ}
    (h : ∀ j, (-(R:ℤ) ≤ l j ∧ l j ≤ R) ∧ (-(R:ℤ) ≤ r j ∧ r j ≤ R) ∧ -(R:ℤ) ≤ t j ∧ t j ≤ R) :
    Supported R (wedge e l r t) := by
  refine Supported.sum univ fun g _ => (Supported.logZ fun j => ?_).mul (sign g)
  have := h j
  simp only [ends]
  split_ifs <;> omega

theorem jump_add (s : ℕ) (j : Fin 3) (x : Site) : jump s j + x = update x j (x j + s) := by
  funext i
  by_cases hi : i = j
  · subst i
    simp [jump,add_comm]
  · simp [jump,hi]

private theorem move_up {C : ℕ → ℝ} {s S K R : ℕ} (hs : 2 ≤ s) (hS : S ≤ K*s)
    (hx : ∀ (e : Fin 3 → Bool) (l r t t' : Site) (g S : ℕ), 2 ≤ g → S ≤ (K+4)*g → Beyond e l r t g S →
      Beyond e l r t' g S → Tame ν.toMeasure C fun σ => wedge e l r t σ - wedge e l r t' σ)
    (e : Fin 3 → Bool) (l : Site) (j : Fin 3) {c : ℤ} (hc : 0 ≤ c) (hc' : c ≤ S)
    (hR : ∀ i, -(R:ℤ) ≤ l i - s ∧ l i + S + 3*s ≤ R) :
    Slack ν s R (fun k => C k + C k + C k) fun σ => corner s e l σ -
      corner s e (update l j (l j + c)) σ := by
  let r : Site := fun i => l i + s
  let b : Site := update r j (l j + s + c)
  let q : Site := update r j (l j + c)
  let l' : Site := update l j (l j + c)
  let l'' : Site := update l j (l j + s)
  let t : Site := fun i => if e i then b i + s else l i - s
  have hb : (fun i => l' i + s) = b := by
    funext i
    by_cases hi : i = j
    · subst i
      simp only [l',b,update_self]
      ring
    · simp [l',b,r,update_of_ne hi]
  have hbi (i : Fin 3) : r i ≤ b i ∧ b i ≤ r i + S := by
    by_cases hi : i = j
    · subst i
      simp only [b,update_self,r]
      omega
    · simp only [b,update_of_ne hi]
      omega
  have hl' (i : Fin 3) : l i ≤ l' i ∧ l' i ≤ l i + S := by
    by_cases hi : i = j
    · subst i
      simp only [l',update_self]
      omega
    · simp only [l',update_of_ne hi]
      omega
  have hl'' (i : Fin 3) : l i ≤ l'' i ∧ l'' i ≤ b i := by
    have := hbi i
    by_cases hi : i = j
    · subst i
      simp only [l'',b,update_self]
      omega
    · simp only [l'',update_of_ne hi]
      simp only [r] at this
      omega
  have hq (i : Fin 3) : l i ≤ q i ∧ q i ≤ b i := by
    have := hbi i
    by_cases hi : i = j
    · subst i
      simp only [q,b,update_self]
      omega
    · simp only [q,b,update_of_ne hi,r]
      omega
  have hK : S+4*s ≤ (K+4)*s := by
    have : (K+4)*s = K*s+4*s := by ring
    omega
  have h₁ (σ : Ω) : wedge e l b t σ = wedge e l r t σ + wedge e l'' b t σ := by
    rw [wedge_split e l b t j (l j + s) σ]
    refine congrArg (wedge e l · t σ + _) ?_
    funext i
    by_cases hi : i = j
    · subst i
      simp [r]
    · simp [b,update_of_ne hi]
  have h₂ (σ : Ω) : wedge e l b t σ = wedge e l q t σ + wedge e l' b t σ := by
    rw [wedge_split e l b t j (l j + c) σ]
    refine congrArg (wedge e l · t σ + _) ?_
    exact update_idem ..
  have h₃ (σ : Ω) : wedge e l q t (StatisticalMechanics.shift (jump s j) σ) =
      wedge e l'' b (jump s j + t) σ := by
    rw [wedge_shift,jump_add,jump_add]
    refine congrArg (wedge e l'' · (jump s j + t) σ) ?_
    simp only [q,b,update_self,update_idem]
    congr 1
    ring
  have a₁ := hx e l r (reach s e l) t s (S+4*s) hs hK (fun i => by
    refine ⟨by simp only [r]; omega,?_⟩
    simp only [reach,r]
    push_cast
    split_ifs <;> omega) fun i => by
    have := hbi i
    refine ⟨by simp only [r]; omega,?_⟩
    simp only [t,r] at this ⊢
    push_cast
    split_ifs <;> omega
  have a₂ := hx e l' b (reach s e l') t s (S+4*s) hs hK (fun i => by
    have h₀ := congrFun hb i
    refine ⟨by omega,?_⟩
    simp only [reach]
    push_cast
    split_ifs <;> omega) fun i => by
    have := hbi i
    have := hl' i
    have h₀ := congrFun hb i
    refine ⟨by omega,?_⟩
    simp only [t] at this ⊢
    push_cast
    split_ifs <;> omega
  have hj (i : Fin 3) : t i ≤ (jump s j + t) i ∧ (jump s j + t) i ≤ t i + s ∧
      (i ≠ j → (jump s j + t) i = t i) ∧ (jump s j + t) j = t j + s := by
    rw [jump_add,update_self]
    by_cases hi : i = j
    · subst i
      rw [update_self]
      exact ⟨by omega,le_rfl,fun h => (h rfl).elim,rfl⟩
    · rw [update_of_ne hi]
      exact ⟨le_rfl,by omega,fun _ => rfl,rfl⟩
  have a₃ := hx e l'' b (jump s j + t) t s (S+4*s) hs hK (fun i => by
    have h₁ := hbi i
    have h₂ := hl'' i
    have h₃ := hj i
    have h₄ : l'' j = l j + s := update_self ..
    refine ⟨h₂.2,?_⟩
    have h₅ : ¬e i → (jump s j + t) i + s ≤ l'' i := fun he => by
      have h₆ : t i = l i - s := ite_eq_right he
      by_cases hi : i = j
      · subst i
        omega
      · rw [h₃.2.2.1 hi]
        omega
    have h₆ : e i → t i = b i + s := fun he => ite_eq_left he
    have h₇ : ¬e i → t i = l i - s := fun he => ite_eq_right he
    simp only [r] at h₁
    push_cast
    split_ifs with he
    · have := h₆ he
      omega
    · have := h₅ he
      have := h₇ he
      omega) fun i => by
    have h₁ := hbi i
    have h₂ := hl'' i
    refine ⟨h₂.2,?_⟩
    simp only [t,r] at h₁ ⊢
    push_cast
    split_ifs <;> omega
  have hX : Supported R (wedge e l q t) := supported_wedge fun i => by
    have h₁ := hR i
    have h₂ := hbi i
    have h₃ := hq i
    simp only [r] at h₂
    refine ⟨by omega,by omega,?_⟩
    simp only [t]
    split_ifs <;> omega
  have hf := (Slack.flux_one (ν := ν) (s := s) (C := fun _ => 0) hX (fun _ => le_rfl) j).neg
  have hsum := (((Slack.of_tame (s := s) (R := R) a₁).add (Slack.of_tame a₂).neg).add
    (Slack.of_tame a₃)).add hf
  convert hsum using 2 with k σ σ
  · ring
  · rw [corner_wedge,corner_wedge]
    change wedge e l r (reach s e l) σ - wedge e l' (fun i => l' i + s) (reach s e l') σ = _
    rw [hb,h₃]
    linear_combination h₂ σ - h₁ σ

/-- All start cells near the origin give the same corner combination. -/
theorem slack_move (hν : IsFreeBoundaryState betaChi ν) (Q : ℕ) : ∃ C : ℕ → ℝ, (∀ k, 0 ≤ C k) ∧
    ∀ (e : Fin 3 → Bool) (s : ℕ) (l l' : Site), 2 ≤ s → (∀ i, |l i| ≤ Q*s) → (∀ i, |l' i| ≤ Q*s) →
      Slack ν s ((3*Q+3)*s) C fun σ => corner s e l σ - corner s e l' σ := by
  obtain ⟨C,hC,hx⟩ := tame_beyond hν (2*Q+4)
  refine ⟨fun k => 3*(C k + C k + C k),fun k => by have := hC k; positivity,?_⟩
  intro e s l l' hs hl hl'
  have hone (x : Site) (j : Fin 3) (y : ℤ) (h₁ : ∀ i, |x i| ≤ Q*s) (h₂ : |y| ≤ Q*s) :
      Slack ν s ((3*Q+3)*s) (fun k => C k + C k + C k) fun σ =>
        corner s e x σ - corner s e (update x j y) σ := by
    have hr (z : Site) (hz : ∀ i, |z i| ≤ Q*s) (i : Fin 3) :
        -(((3*Q+3)*s : ℕ):ℤ) ≤ z i - s ∧ z i + ((2*Q*s : ℕ):ℤ) + 3*s ≤ ((3*Q+3)*s : ℕ) := by
      have h₃ := abs_le.mp (hz i)
      push_cast
      have h₄ : (0:ℤ) ≤ Q*s := by positivity
      constructor <;> linarith only [h₃.1,h₃.2,h₄,(Int.natCast_nonneg s)]
    have h₃ := abs_le.mp (h₁ j)
    have h₄ := abs_le.mp h₂
    have h₅ : ((2*Q*s : ℕ):ℤ) = 2*(Q*s) := by push_cast; ring
    rcases le_total (x j) y with h | h
    · have hh := move_up hs (S := 2*Q*s) le_rfl hx e x j (c := y - x j) (by omega) (by omega) (hr x h₁)
      rwa [add_sub_cancel] at hh
    · have hh := (move_up hs (S := 2*Q*s) le_rfl hx e (update x j y) j (c := x j - y) (by omega)
        (by omega) (hr _ fun i => by
          by_cases hi : i = j
          · subst i
            rwa [update_self]
          · rw [update_of_ne hi]
            exact h₁ i)).neg
      rw [update_self,add_sub_cancel,update_idem,update_eq_self] at hh
      simpa only [neg_sub] using hh
  let x₁ := update l 0 (l' 0)
  let x₂ := update x₁ 1 (l' 1)
  have hq : update x₂ 2 (l' 2) = l' := by
    funext j
    fin_cases j <;> simp [x₂,x₁]
  have b₁ (i : Fin 3) : |x₁ i| ≤ Q*s := by
    have := hl i
    have := hl' i
    fin_cases i <;> simpa [x₁]
  have b₂ (i : Fin 3) : |x₂ i| ≤ Q*s := by
    have := hl i
    have := hl' i
    fin_cases i <;> simpa [x₂,x₁]
  have c₁ := hone l 0 (l' 0) hl (hl' 0)
  have c₂ := hone x₁ 1 (l' 1) b₁ (hl' 1)
  have c₃ := hone x₂ 2 (l' 2) b₂ (hl' 2)
  rw [hq] at c₃
  convert (c₁.add c₂).add c₃ using 2 with k σ
  · ring
  · ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
end
