module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Moment.Packed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Amplitude.Stage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Use both gains in the logarithm of the resolved wave. First
normalize the event bound, so the moment norm is linear in its
constant. The two packings then cost the same square of the scale
ratio as a single classical observation. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Moment

open Finset MeasureTheory StatisticalMechanics UniqueCFT.Entropy
open NonGaussian (betaChi)
open Equator.Prior (flat)
open Equator.Prior.Volume (Config Weight ends_disjoint ends_record integrable inside_flat)
open Equator.Prior.Sheet (Tame Thin powerCost powerCost_nonneg power_moment)
open Turn (ensemble Weak)
open Block (energy)
open Amplitude (above Mirror log_kernel continuous_above)

variable {μ : Measure Config} [IsProbabilityMeasure μ] {F : Config → ℝ} {C δ Q : ℝ}
    {ν : ProbabilityMeasure Config} {n : ℕ} {Z A B : Finset Sweep.Site} {T : Finset Site}

theorem positive (h : Tame μ F C δ) : Tame μ (fun σ => max (F σ) 0) C δ := by
  refine ⟨h.finite.sup (integrable_const _),fun E he => ?_⟩
  simpa only [max_assoc,max_self] using h.event E he

theorem moment (hf : Continuous F) (hp : ∀ σ, 0 ≤ F σ) (h : Tame μ F C δ) (hC : 0 < C)
    (hδ : 0 < δ) (hδ' : δ < 1) :
    (∫ σ, F σ ^ (1+δ) ∂μ) ≤ ((powerCost 1 δ + 1)*C)^(1+δ) := by
  have hm := power_moment (h.finite.div_const C) (hf.measurable.div_const C)
    (fun σ => div_nonneg (hp σ) hC.le) zero_le_one hδ hδ' (fun E he => by
      have hh := h.event E he
      simp only [max_eq_left (hp _)] at hh
      rw [integral_div,one_mul,div_le_iff₀' hC]
      exact hh)
  have he := hm.2
  simp only [Real.div_rpow (hp _) hC.le,integral_div] at he
  rw [Real.mul_rpow (by have := powerCost_nonneg zero_le_one hδ hδ'; positivity) hC.le]
  refine ((div_le_iff₀ (Real.rpow_pos_of_pos hC _)).mp he).trans ?_
  have hh : 1 ≤ powerCost 1 δ + 1 := le_add_of_nonneg_left (powerCost_nonneg zero_le_one hδ hδ')
  exact mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right zero_le_one).trans
    (Real.self_le_rpow_of_one_le hh (le_add_of_nonneg_right hδ.le))) (by positivity)

theorem above_tame (u : Mirror n) (c : Equator.Prior.Cut n Z A B T)
    (h₁ : Tame (ensemble u.law).toMeasure (gain u.law (flat Z) (flat A) (flat B)) C δ)
    (h₂ : Tame (ensemble u.law).toMeasure (gain u.law (flat Z) T (flat A ∪ flat B)) C δ) :
    Tame (ensemble u.law).toMeasure (above u Z A B T 0) (C+C) δ := by
  have hg : gain u.law (flat Z) T (flat A ∪ flat B) = gain u.law (flat Z) (flat A ∪ flat B) T := by
    funext σ
    rw [gain,gain,union_right_comm]
    ring
  rw [hg,gain_info u.law (ends_record c)] at h₂
  rw [gain_info u.law (ends_disjoint c)] at h₁
  refine ((positive h₁).add (positive h₂)).dominate (integrable (continuous_above u 0) _)
    (.of_forall fun σ => ?_)
  rw [above,log_kernel u c,sub_zero]
  refine max_le (add_nonneg (le_max_right _ _) (le_max_right _ _)) (add_le_add ?_ (le_max_left _ _))
  exact (div_le_div_of_nonneg_right (le_max_left _ _) zero_le_two).trans
    (div_le_self (le_max_right _ _) (by norm_num))

theorem charge (hν : IsFreeBoundaryState betaChi ν) (hQ : 0 ≤ Q) :
    ∃ p D : ℝ, 1 < p ∧ 0 < D ∧
    ∀ {R N n : ℕ} (u : Mirror n) {Z A B : Finset Sweep.Site} {T : Finset Site} {m : ℝ},
      Equator.Prior.Cut n Z A B T → 2 ≤ R → R ≤ N → 0 ≤ u.field → 0 ≤ m →
      energy ν m (80*R) ≤ 1 → (∀ E ⊆ flat Z ∪ (flat A ∪ flat B) ∪ T, Thin E Q) →
      flat A ∪ T ⊆ move 0 (box N) → (∀ x ∈ flat A ∪ T, Weak u.field m R x) →
      (∀ x ∈ flat A, ∀ y ∈ flat B, 4*(R:ℝ) < dist x y) →
      (∀ x ∈ T, ∀ y ∈ flat A ∪ flat B, 4*(R:ℝ) < dist x y) →
      (u.law.expect fun σ => above u Z A B T 0 σ ^ p) ≤ (D*((N:ℝ)/R)^2)^p := by
  obtain ⟨δ,C,hδ,hδ',hC,h⟩ := packed hν hQ
  have hδ₁ : δ < 1 := by linarith
  have h₁ := powerCost_nonneg zero_le_one hδ hδ₁
  refine ⟨1+δ,(powerCost 1 δ + 1)*(C+C),by linarith,by positivity,?_⟩
  intro R N n u Z A B T m c hR hN hf hm he ht hx hw hab htab
  obtain ⟨hz,ha,hb⟩ := inside_flat c
  have h₂ := h hR hN hf hm he (union_subset (union_subset hz ha) hb)
    (fun E hE => ht E (hE.trans (by grind))) (subset_union_left.trans hx)
    (fun x h => hw x (mem_union_left _ h)) hab
  have h₃ := h hR hN hf hm he (union_subset (union_subset hz c.inside) (union_subset ha hb))
    (fun E hE => ht E (hE.trans (by grind))) (subset_union_right.trans hx)
    (fun x h => hw x (mem_union_right _ h)) htab
  have hR' : 0 < R := by omega
  have hN' : 0 < N := hR'.trans_le hN
  rw [← average, mul_assoc,add_mul C C]
  exact moment (continuous_above u 0) (fun _ => le_max_left _ _) (above_tame u c h₂ h₃)
    (by positivity) hδ hδ₁

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Moment
