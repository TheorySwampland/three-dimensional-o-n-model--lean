module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Power.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! At a single reference scale a separated tuple estimate implies
a uniform estimate on every smaller cube. The dyadic stride is chosen
only after the order of the moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Power

open Filter
open scoped Topology InnerProductSpace

open NonGaussian Encounter Relative NearLeg MeasureTheory
open scoped Classical

variable {Ω : Type} [MeasurableSpace Ω] {F : Relative.Clock Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {B : Finset Site} {o a b : Site} {l m L i j s n v k : ℕ} {f : Site → ℝ}


variable {A : Finset Site} {C P X : ℝ}

def factor (m i : ℕ) := ((2:ℝ)^i)^(m-3)

theorem factor_pos (m i : ℕ) : 0 < factor m i := by unfold factor; positivity

def Saves (m n : ℕ) := 2 * penalty m * ((2:ℝ)^n)^3 ≤ factor m n

theorem stride (hm : 7 ≤ m) : ∃ n : ℕ, 1 ≤ n ∧ Saves m n := by
  obtain ⟨n,hn,h⟩ := ((eventually_ge_atTop (1:ℕ)).and
    ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually_ge_atTop
      (2 * penalty m))).exists
  refine ⟨n,hn,?_⟩
  calc
    2 * penalty m * ((2:ℝ)^n)^3 ≤ (2:ℝ)^n * ((2:ℝ)^n)^3 := mul_le_mul_of_nonneg_right h (by positivity)
    _ = ((2:ℝ)^n)^4 := by ring
    _ ≤ factor m n := pow_le_pow_right₀ (one_le_pow₀ one_le_two) (by omega)

def Recursive (F : Relative.Clock Ω) (μ : Measure Ω) (a b : Site) (A : Finset Site)
    (m n k v : ℕ) (P X : ℝ) : Prop :=
  ∀ (i : ℕ), k ≤ i → n+(i+1) ≤ v → ∀ o, block o (n+(i+1)) ⊆ A →
    ∃ W : ℝ, 0 ≤ W ∧ Apart F μ a b (block o (n+(i+1))) m (2^i) W ∧
      (((2:ℝ)^(n+(i+1)))^3)^m * W ≤ P * (factor m (n+(i+1)) * X)

private theorem base (hm : μ.real Set.univ ≤ P * X) (hx : 0 ≤ X) (hp : 0 ≤ P)
    (hc : (((2:ℝ)^(n+k))^3)^m * P ≤ C) (hi : i ≤ n+k) (o : Site) :
    F.power μ (block o i) m ≤ C * (factor m i * X) := by
  have hcard : ∀ s, F.spent (block o i) s ≤ ((2:ℝ)^(n+k))^3 := by
    intro s
    refine (F.le_card _ s).trans ?_
    rw [block_card]
    exact pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ one_le_two hi) _
  let V := (((2:ℝ)^(n+k))^3)^m
  have hV : 0 ≤ V := by unfold V; positivity
  have hh : 0 ≤ C := le_trans (mul_nonneg hV hp) hc
  refine (integral_mono (F.integrable_power μ (block o i) m) (integrable_const V)
    (fun s => pow_le_pow_left₀ (F.nonneg _ s) (hcard s) m)).trans ?_
  rw [integral_const,smul_eq_mul,mul_comm]
  refine (mul_le_mul_of_nonneg_left hm hV).trans ?_
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hc hx).trans
    (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hx
      (one_le_pow₀ (one_le_pow₀ one_le_two))) hh)

private theorem reduce (h : Saves m n) (hp : 4^m * P ≤ C/2)
    (hx : 0 ≤ X) (hc : 0 ≤ C) (i : ℕ) :
    penalty m * (((2:ℝ)^n)^3 * (C * (factor m i * X))) +
        4^m * (P * (factor m (n+i) * X)) ≤ C * (factor m (n+i) * X) := by
  have he : factor m (n+i) = factor m n * factor m i := by
    rw [factor,pow_add,mul_pow]; rfl
  have h₁ := mul_le_mul_of_nonneg_right h
    (mul_nonneg hc (mul_nonneg (factor_pos m i).le hx))
  have h₂ := mul_le_mul_of_nonneg_right hp (mul_nonneg (factor_pos m (n+i)).le hx)
  rw [he] at h₂ ⊢
  linarith only [h₁,h₂]

theorem bound (hm : 0 < m) (hn : 1 ≤ n) (hs : Saves m n)
    (hp : 0 ≤ P) (hx : 0 ≤ X) (hc : (((2:ℝ)^(n+k))^3)^m * P ≤ C)
    (hu : 4^m * P ≤ C/2) (ht : μ.real Set.univ ≤ P * X)
    (hr : Recursive F μ a b A m n k v P X) (hi : i ≤ v) (hA : block o i ⊆ A) :
    F.power μ (block o i) m ≤ C * (factor m i * X) := by
  have hC := le_trans (by positivity : 0 ≤ (((2:ℝ)^(n+k))^3)^m * P) hc
  induction i using Nat.strong_induction_on generalizing o with
  | ind i ih =>
    by_cases hb : i ≤ n+k
    · exact base ht hx hp hc hb o
    obtain ⟨s,rfl⟩ : ∃ s, i = n+(s+1) := ⟨i-n-1,by omega⟩
    obtain ⟨W,hW,h₁,h₂⟩ := hr s (by omega) hi o hA
    have he : block o (n+(s+1)) = cube o (2^n*(2*2^s)) := by rw [block,pow_add,pow_succ']
    rw [he] at hA h₁ ⊢
    have hh := step (one_le_pow₀ one_le_two) (one_le_pow₀ one_le_two) hm hW h₁
    rw [← he,block_card] at hh
    rw [← he]
    refine hh.trans (le_trans (add_le_add
      (mul_le_mul_of_nonneg_left ?_ (by unfold penalty; positivity))
      (mul_le_mul_of_nonneg_left h₂ (by positivity))) (reduce hs hu hx hC (s+1)))
    have h₃ (u : Fin 3 → Fin (2^n)) :
        F.power μ (cell o (2*2^s) u) m ≤ C * (factor m (s+1) * X) := by
      have eq : cell o (2*2^s) u = block (child o (2*2^s) u) (s+1) := by
        rw [block,pow_succ']; rfl
      rw [eq]
      exact ih (s+1) (by omega) (by omega) (by rw [← eq]; exact (child_cube_subset _ _ _).trans hA)
    refine (Finset.sum_le_card_nsmul _ _ _ (fun u _ => h₃ u)).trans_eq ?_
    simp only [Finset.card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,
      Nat.cast_pow,Nat.cast_two]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Power
end
