module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Frozen
public import Mathlib.Algebra.BigOperators.Field

/-! The first order of the frozen tables controls the observed values at the time of their own
readings, non-gaussianity/positive/active.md, the section on the time of activity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Endpoint

open Finset

variable {V : Type} [Fintype V] [DecidableEq V] {K m J : ℕ} {site : Fin K → V}

omit [Fintype V] [DecidableEq V] in
/-- A single slot has the shape weight one. -/
theorem square_one {A : ℝ} {L T : ℕ} (hL : 1 ≤ L) (H : V → ℕ) (v : ℝ) (x : Fin 1 → V) :
    square A L T H v x = 1 / v^2 := by
  have h : Shape.cost A L T (H ∘ x) = 0 := by
    refine sum_eq_zero fun t _ => ?_
    split_ifs with ht
    · obtain ⟨a,ha⟩ := ht
      have h₁ : Shape.above (H ∘ x) t = 0 := by
        rw [Shape.above,card_eq_zero,filter_eq_empty_iff]
        intro b _
        rw [Subsingleton.elim b a]
        exact not_lt.mpr ha
      rw [h₁,Shape.load,Icc_eq_empty (by omega),sum_empty]
    · rfl
  rw [square,Shape.weight,h]
  simp

omit [Fintype V] in
/-- The endpoint of a single slot at one of its own readings has a mass at least one eighth of
the length of a phase. -/
theorem mass_own (k : Fin K) (hc : count site (site k) k < m) (hm : 1 ≤ m) :
    1 / (8*m) ≤ mass site m (fun _ : Fin 1 => site k) k := by
  have h := mass_ge (r := 1) (fun _ => site k) k hc (by omega)
  have h₁ : alive site m (fun _ : Fin 1 => site k) k = life site m (site k) k := by
    simp [alive]
  have h₂ : #{a : Fin 1 | (fun _ : Fin 1 => site k) a = site k} = 1 := by simp
  rw [h₁,h₂] at h
  refine le_trans ?_ h
  have h₃ := half_le_life hc
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have h₄ := mul_le_mul_of_nonneg_left h₃ (by positivity : (0:ℝ) ≤ ((1:ℕ):ℝ)/(4*m))
  refine le_trans (le_of_eq ?_) h₄
  push_cast
  field_simp
  norm_num

/-- The mean square change of the observed values at their own readings is paid by the change of
the frozen tables of the first order. -/
theorem read_le {A : ℝ} {L T : ℕ} (hL : 1 ≤ L) (H : V → ℕ) {v : ℝ} (hv : 0 < v)
    (hm : ∀ x, count site x K ≤ m) (hm1 : 1 ≤ m) (hJ : 1 ≤ J) (φ : ℕ → V → ℝ) (Z Z₀ : Cell J K V → ℝ)
    (hZ : ∀ (k : Fin K), Z ⟨⟨1,by omega⟩,fun _ => site k,k.castSucc⟩ =
      coef site m A L T H v (⟨⟨1,by omega⟩,fun _ => site k,k.castSucc⟩ : Cell J K V) * φ k (site k))
    (hZ₀ : ∀ (k : Fin K), Z₀ ⟨⟨1,by omega⟩,fun _ => site k,k.castSucc⟩ =
      coef site m A L T H v (⟨⟨1,by omega⟩,fun _ => site k,k.castSucc⟩ : Cell J K V) * φ 0 (site k)) :
    (∑ k : Fin K, (φ k (site k) - φ 0 (site k)) ^ 2) / m ≤ 8 * v^2 * ∑ a, (Z a - Z₀ a) ^ 2 := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm1
  let c (k : Fin K) : Cell J K V := ⟨⟨1,by omega⟩,fun _ => site k,k.castSucc⟩
  have hc (k : Fin K) : count site (site k) k < m := by
    have h := (count_mono (site := site) (site k) (Nat.succ_le_of_lt k.isLt)).trans (hm (site k))
    rw [Nat.succ_eq_add_one,count_succ] at h
    omega
  have hinj : Function.Injective c := fun k k' h => by
    have h₁ : (k.castSucc : Fin (K+1)) = k'.castSucc := by
      simp only [c,Sigma.mk.injEq,heq_eq_eq,Prod.mk.injEq,true_and] at h
      exact h.2
    exact Fin.castSucc_injective K h₁
  have h₁ (k : Fin K) : (φ k (site k) - φ 0 (site k)) ^ 2 / m ≤ 8 * v^2 * (Z (c k) - Z₀ (c k)) ^ 2 := by
    rw [hZ k,hZ₀ k,← mul_sub,mul_pow,coef_sq hv]
    simp only
    rw [square_one hL H v]
    have h₂ := mass_own (m := m) k (hc k) hm1
    have h₃ := mul_le_mul_of_nonneg_right h₂ (sq_nonneg (φ k (site k) - φ 0 (site k)))
    have h₄ : 8 * v^2 * (1/v^2 * mass site m (fun _ : Fin 1 => site k) (k.castSucc : Fin (K+1)) *
        (φ k (site k) - φ 0 (site k)) ^ 2) = 8 * (mass site m (fun _ : Fin 1 => site k) k *
          (φ k (site k) - φ 0 (site k)) ^ 2) := by
      rw [Fin.val_castSucc]
      field_simp
    rw [h₄]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h₃ (by norm_num : (0:ℝ) ≤ 8))
    field_simp
  rw [sum_div]
  refine (sum_le_sum fun k _ => h₁ k).trans ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← sum_image (s := univ) (g := c) (f := fun a => (Z a - Z₀ a) ^ 2) fun k _ k' _ h => hinj h]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Endpoint
end
