module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full.Layer

/-! The chains of two and three marks on the mean of nested shells. With many shells twice the second chain is close to one and six times the third chain is at most slightly larger than one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full

open MeasureTheory Filter
open State
open Height.Wave (Space)
open scoped Topology
variable {U g : Space → ℝ} {ε C : ℝ} {m j : ℕ} {ξ : ℕ → Space → ℝ} {y : Space}

/-- One more mark in front of a chain. -/
def chained (U ζ : Space → ℝ) (g : Space → ℝ) : Space → ℝ := pot U fun y => ζ y * g y

theorem sum_index (m : ℕ) : ∑ i ∈ Finset.range m, (i:ℝ) = m*((m:ℝ)-1)/2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ,ih]; push_cast; ring

theorem sum_square (m : ℕ) : ∑ i ∈ Finset.range m, (i:ℝ)^2 ≤ (m:ℝ)^3/3 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    push_cast
    have : (0:ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith only [ih,this]

namespace Nested

theorem plain_continuous (h : Nested U C ε m ξ) : Continuous (pot U (mean_shell m ξ)) :=
  h.core.pot_continuous h.window

theorem plain_nonneg (h : Nested U C ε m ξ) (x : Space) : 0 ≤ pot U (mean_shell m ξ) x :=
  h.core.pot_nonneg h.window.nonneg x

theorem marked_window (h : Nested U C ε m ξ) (hg : Continuous g) (hn : ∀ x, 0 ≤ g x) (i : ℕ) :
    Window (fun y => ξ i y * g y) ε :=
  ⟨(h.ring i).window.continuous.mul hg,fun y => mul_nonneg ((h.ring i).window.nonneg y) (hn y),
    fun y hy => by rw [(h.ring i).window.outside y hy,zero_mul]⟩

theorem second (h : Nested U C ε m ξ) (hj : j < m) (hy : ξ j y ≠ 0) :
    chained U (mean_shell m ξ) (pot U (mean_shell m ξ)) y ≤ ((j:ℝ)^2/2 + m*(C^2+4*C+3))/m^2 := by
  have hm := h.pos
  have hm1 : (1:ℝ) ≤ m := Nat.one_le_cast.mpr h.size
  have hC := h.one
  have hjm : (j:ℝ) + 1 ≤ m := by exact_mod_cast hj
  have hj0 : (0:ℝ) ≤ j := Nat.cast_nonneg j
  have hb (i : ℕ) (hi : i ∈ Finset.range m) :
      pot U (fun y => ξ i y * pot U (mean_shell m ξ) y) y ≤ ((i:ℝ)+C+1)/m *
        ((if i < j then 1 else 0) + (if i = j then C else 0) + (m:ℝ)⁻¹) := by
    refine (h.core.pot_bound (h.ring i).window (h.marked_window h.plain_continuous h.plain_nonneg i)
      (fun z hz => (h.first (Finset.mem_range.mp hi) hz).2) y).trans ?_
    exact mul_le_mul_of_nonneg_left (h.upper i hy) (by positivity)
  rw [chained,h.pot_mark h.plain_continuous h.plain_nonneg]
  have hs : ∑ i ∈ Finset.range m, ((i:ℝ)+C+1)/m *
      ((if i < j then 1 else 0) + (if i = j then C else 0) + (m:ℝ)⁻¹) =
        ((j*((j:ℝ)-1)/2 + j*(C+1)) + (j+C+1)*C + (m*((m:ℝ)-1)/2+m*(C+1))/m)/m := by
    have h₁ : ∑ i ∈ Finset.range m, ((i:ℝ)+C+1)*(if i < j then 1 else 0) = j*((j:ℝ)-1)/2 + j*(C+1) := by
      simp only [mul_ite,mul_one,mul_zero]
      rw [count hj fun i => (i:ℝ)+C+1]
      simp only [add_assoc]
      rw [Finset.sum_add_distrib,sum_index,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    have h₂ : ∑ i ∈ Finset.range m, ((i:ℝ)+C+1)*(if i = j then C else 0) = (j+C+1)*C := by
      simp only [mul_ite,mul_zero]
      rw [Finset.sum_ite_eq' _ j fun i => ((i:ℝ)+C+1)*C,ite_eq_left (Finset.mem_range.mpr hj)]
    have h₃ : ∑ i ∈ Finset.range m, ((i:ℝ)+C+1)*(m:ℝ)⁻¹ = (m*((m:ℝ)-1)/2+m*(C+1))/m := by
      rw [← Finset.sum_mul,div_eq_mul_inv]
      simp only [add_assoc]
      rw [Finset.sum_add_distrib,sum_index,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    rw [← h₁,← h₂,← h₃,← Finset.sum_add_distrib,← Finset.sum_add_distrib,Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  refine (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum hb).trans_eq hs) (inv_nonneg.mpr hm.le)).trans ?_
  rw [inv_mul_eq_div,div_div,← sq]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have h₄ : (m*((m:ℝ)-1)/2+m*(C+1))/m = ((m:ℝ)-1)/2+(C+1) := by field_simp
  rw [h₄]
  nlinarith only [hm1,hC,hjm,hj0,mul_nonneg (sub_nonneg.mpr hm1) (sub_nonneg.mpr hC),
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hm1) (sub_nonneg.mpr hC)) (sub_nonneg.mpr hC),
    mul_nonneg (sub_nonneg.mpr hC) (sub_nonneg.mpr hjm)]

theorem second_center (h : Nested U C ε m ξ) :
    1-3/m ≤ 2*chained U (mean_shell m ξ) (pot U (mean_shell m ξ)) 0 ∧
      2*chained U (mean_shell m ξ) (pot U (mean_shell m ξ)) 0 ≤ 1+(2*C+1)/m := by
  have hm := h.pos
  rw [chained,h.pot_mark h.plain_continuous h.plain_nonneg]
  have hu : ∑ i ∈ Finset.range m, pot U (fun y => ξ i y * pot U (mean_shell m ξ) y) 0 ≤
      ∑ i ∈ Finset.range m, ((i:ℝ)+(C+1))/m := Finset.sum_le_sum fun i hi => by
    refine (h.core.pot_bound (h.ring i).window (h.marked_window h.plain_continuous h.plain_nonneg i)
      (fun z hz => (h.first (Finset.mem_range.mp hi) hz).2) 0).trans_eq ?_
    rw [(h.ring i).one,mul_one,add_assoc]
  have hl : ∑ i ∈ Finset.range m, ((i:ℝ)+(-1))/m ≤
      ∑ i ∈ Finset.range m, pot U (fun y => ξ i y * pot U (mean_shell m ξ) y) 0 := Finset.sum_le_sum fun i hi => by
    refine le_trans (le_of_eq ?_) (h.core.pot_lower (h.ring i).window
      (h.marked_window h.plain_continuous h.plain_nonneg i)
      (fun z hz => (h.first (Finset.mem_range.mp hi) hz).1) 0)
    rw [(h.ring i).one,mul_one,← sub_eq_add_neg]
  have hs (c : ℝ) : ∑ i ∈ Finset.range m, ((i:ℝ)+c)/m = ((m:ℝ)-1)/2+c := by
    rw [← Finset.sum_div,Finset.sum_add_distrib,sum_index,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    field_simp
  rw [hs] at hu hl
  have hu' := mul_le_mul_of_nonneg_left hu (inv_nonneg.mpr hm.le)
  have hl' := mul_le_mul_of_nonneg_left hl (inv_nonneg.mpr hm.le)
  constructor
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hl' zero_le_two)
    field_simp
    ring
  · refine (mul_le_mul_of_nonneg_left hu' zero_le_two).trans_eq ?_
    field_simp
    ring

theorem third_center (h : Nested U C ε m ξ) :
    6*chained U (mean_shell m ξ) (chained U (mean_shell m ξ) (pot U (mean_shell m ξ))) 0 ≤
      1+6*(C^2+4*C+3)/m := by
  have hm := h.pos
  let R := chained U (mean_shell m ξ) (pot U (mean_shell m ξ))
  have hw := h.core.mark h.window h.window
  have hc : Continuous R := h.core.pot_continuous hw
  have hn (x : Space) : 0 ≤ R x := h.core.pot_nonneg hw.nonneg x
  rw [chained,h.pot_mark hc hn]
  have hu : ∑ i ∈ Finset.range m, pot U (fun y => ξ i y * R y) 0 ≤
      ∑ i ∈ Finset.range m, ((i:ℝ)^2/2 + m*(C^2+4*C+3))/m^2 := Finset.sum_le_sum fun i hi => by
    refine (h.core.pot_bound (h.ring i).window (h.marked_window hc hn i)
      (fun z hz => h.second (Finset.mem_range.mp hi) hz) 0).trans_eq ?_
    rw [(h.ring i).one,mul_one]
  have hs : ∑ i ∈ Finset.range m, ((i:ℝ)^2/2 + m*(C^2+4*C+3))/m^2 ≤ m/6+(C^2+4*C+3) := by
    rw [← Finset.sum_div,Finset.sum_add_distrib,← Finset.sum_div,Finset.sum_const,Finset.card_range,
      nsmul_eq_mul,div_le_iff₀ (by positivity)]
    nlinarith only [sum_square m]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hu.trans hs) (inv_nonneg.mpr hm.le))
    (by norm_num : (0:ℝ) ≤ 6)).trans_eq ?_
  field_simp

end Nested

/-- A clock window near the centre whose three first chains look like those of a fixed time one. -/
theorem Core.clock (h : Core U) (hε : 0 < ε) : ∃ ζ : Space → ℝ, Window ζ ε ∧
    (∃ ρ : ℝ, 0 < ρ ∧ ∀ x, ‖x‖ ≤ ρ → ζ x = 0) ∧ pot U ζ 0 = 1 ∧
    1-ε ≤ 2*chained U ζ (pot U ζ) 0 ∧ 2*chained U ζ (pot U ζ) 0 ≤ 1+ε ∧
      6*chained U ζ (chained U ζ (pot U ζ)) 0 ≤ 1+ε := by
  obtain ⟨C,hC,hh⟩ := h.nest
  obtain ⟨m,hm⟩ := exists_nat_ge ((6*(C^2+4*C+3))/ε)
  have hK : 0 < 6*(C^2+4*C+3) := by positivity
  have hm₀ : (0:ℝ) < m := (div_pos hK hε).trans_le hm
  obtain ⟨ξ,hξ,hf⟩ := hh ε (m:ℝ)⁻¹ hε (inv_pos.mpr hm₀)
  have hN : Nested U C ε m ξ := ⟨h,Nat.cast_pos.mp hm₀,hC,hξ,hf⟩
  have hl : 6*(C^2+4*C+3)/m ≤ ε := (div_le_comm₀ hε hm₀).mp hm
  have h₁ : 3/(m:ℝ) ≤ ε := (div_le_div_of_nonneg_right (by nlinarith only [hC]) hm₀.le).trans hl
  have h₂ : (2*C+1)/(m:ℝ) ≤ ε := (div_le_div_of_nonneg_right (by nlinarith only [hC]) hm₀.le).trans hl
  have hc := hN.second_center
  refine ⟨mean_shell m ξ,hN.window,?_,?_,by linarith [hc.1],by linarith [hc.2],by linarith [hN.third_center]⟩
  · have hp : ∃ ρ : ℝ, 0 < ρ ∧ ∀ i ∈ Finset.range m, ∀ x, ‖x‖ ≤ ρ → ξ i x = 0 := by
      generalize Finset.range m = s
      induction s using Finset.induction_on with
      | empty => exact ⟨1,one_pos,by simp⟩
      | insert i s _ ih =>
        obtain ⟨a,ha,h₁⟩ := ih
        obtain ⟨b,hb,h₂⟩ := (hξ i).hollow
        refine ⟨min a b,lt_min ha hb,fun k hk x hx => ?_⟩
        rcases Finset.mem_insert.mp hk with rfl | hk
        · exact h₂ x (hx.trans (min_le_right ..))
        · exact h₁ k hk x (hx.trans (min_le_left ..))
    obtain ⟨ρ,hρ,hz⟩ := hp
    exact ⟨ρ,hρ,fun x hx => by rw [mean_shell,Finset.sum_eq_zero fun i hi => hz i hi x hx,mul_zero]⟩
  · rw [hN.pot_plain,Finset.sum_congr rfl fun i _ => (hξ i).one,Finset.sum_const,Finset.card_range,
      nsmul_eq_mul,mul_one,inv_mul_cancel₀ hm₀.ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full
end
