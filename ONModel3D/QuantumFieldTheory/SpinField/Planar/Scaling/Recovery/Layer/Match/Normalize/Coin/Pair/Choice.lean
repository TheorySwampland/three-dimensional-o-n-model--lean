module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Normalize.Coin.Pair.Mean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Choose the approximation radius and slope tolerance before the
replacement table. Large separations use the total variation bound,
so only the second amplitude needs an a priori upper bound. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Normalize.Coin.Pair

open MeasureTheory
open Draw (variation)
open UniqueCFT.Report (Law)
open Scaling.Equator.Window.Ramp.Budget.Plan.Scale (State)
local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D U : E → Law A} {C V η : ℝ}

private theorem budget (hη : 0 < η) (hV : 0 ≤ V) (C M H : ℝ) :
    ∃ N δ : ℝ, 0 < N ∧ 0 < δ ∧ ∀ {a b d : ℝ}, (a-b)^2 ≤ M*d^2 →
      4*H^2 * (C^2 * (δ*d^2) + price C N δ δ V * (a-b)^2) ≤ η*d^2 := by
  let W := 1+C^2*(4+16*V)
  obtain ⟨δ,hδ,hs⟩ := exists_pos_mul_lt hη (4*H^2*(C^2+W*M))
  let N := (Real.sqrt δ)⁻¹
  have hn : N^2 = δ⁻¹ := by unfold N; rw [inv_pow,Real.sq_sqrt hδ.le]
  have he : price C N δ δ V = W * δ := by
    rw [price,hn]
    unfold W
    field_simp
  refine ⟨N,δ,by unfold N; positivity,hδ,fun {a b d} hd => ?_⟩
  rw [he]
  have hw : 0 ≤ W := by unfold W; positivity
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hd (mul_nonneg hw hδ.le))) (by positivity)).trans ?_
  exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right hs.le (sq_nonneg d))

private theorem amplitudes (hη : 0 < η) (hi M : ℝ) :
    ∃ P : ℝ, 0 < P ∧ ∀ {a b d : ℝ}, 0 < b → b ≤ hi → (a-b)^2 ≤ M*d^2 →
      η*d^2 ≤ 4 → |a| ≤ P ∧ |b| ≤ P := by
  let L := Real.sqrt (|M| *(4/η))
  have hL : 0 ≤ L := Real.sqrt_nonneg _
  refine ⟨L+|hi|+1,by positivity,fun {a b d} hb hb' hd hu => ?_⟩
  have h₁ : d^2 ≤ 4/η := (le_div_iff₀ hη).mpr (by rwa [mul_comm])
  have h₂ : |a-b| ≤ L := Real.le_sqrt_of_sq_le (by
    rw [sq_abs]
    exact hd.trans (mul_le_mul (le_abs_self _) h₁ (sq_nonneg _) (abs_nonneg _)))
  have h₃ : |b| ≤ |hi| := by rw [abs_of_pos hb]; exact hb'.trans (le_abs_self _)
  constructor
  · have h := abs_add_le (a-b) b
    rw [sub_add_cancel] at h
    exact (h.trans (add_le_add h₂ h₃)).trans (lt_add_one _).le
  · linarith only [hL,h₃]

theorem perturb (hη : 0 < η) (hV : 0 ≤ V) (C M hi : ℝ) (hD : ∀ w, Continuous (fun x => (D x).mass w)) :
    ∃ R δ : ℝ, 0 < R ∧ 0 < δ ∧ ∀ {U : E → Law A}, Change D U C R δ →
    ∀ {π : State} {X Y Z : Ω → E} {a b d : ℝ},
      0 < b → b ≤ hi → (a-b)^2 ≤ M*d^2 → Continuous X → Continuous Y → Continuous Z →
      (∫ σ, ‖Z σ‖^4 ∂π.toMeasure) ≤ V →
      (∫ σ, ‖Y σ-Z σ‖^2 ∂π.toMeasure) ≤ δ →
      (∫ σ, ‖X σ-a • Y σ‖^2 ∂π.toMeasure) ≤ δ*d^2 →
      (∫ σ, variation (D (X σ)) (D (b • Y σ)) ^ 2 ∂π.toMeasure) ≤ η/4*d^2 →
      (∫ σ, variation (U (X σ)) (U (b • Y σ)) ^ 2 ∂π.toMeasure) ≤ η*d^2 := by
  obtain ⟨P,hP,hbox⟩ := amplitudes hη hi M
  obtain ⟨N,δ,hN,hδ,hcost⟩ := budget (half_pos hη) hV C M (Fintype.card A)
  refine ⟨P*N,δ,mul_pos hP hN,hδ,?_⟩
  intro U hu π X Y Z a b d hb hb' hd hx hy hz hv ht hw hT
  rcases le_total (η*d^2) 4 with hs | hs
  · obtain ⟨ha,hb₁⟩ := hbox hb hb' hd hs
    refine (mean hD hu hN ha hb₁ hx hy hz hv ht hw).trans ?_
    exact (add_le_add (mul_le_mul_of_nonneg_left hT zero_le_two) (hcost hd)).trans_eq (by ring)
  refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (integrable_const (4:ℝ))
    (.of_forall fun σ => ?_)).trans ?_
  · have h : 0 ≤ variation (U (X σ)) (U (b • Y σ)) := Finset.sum_nonneg fun _ _ => abs_nonneg _
    exact (pow_le_pow_left₀ h (Normalize.bounded _ _) 2).trans_eq (by norm_num)
  · simpa only [integral_const,probReal_univ,one_smul] using hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Normalize.Coin.Pair
end
