module

public import ONModel3D.StatisticalMechanics.Stiffness.Shell.Flow
public import ONModel3D.StatisticalMechanics.Stiffness.Shell.Fine
public import ONModel3D.StatisticalMechanics.Stiffness.Shell.Far
public import ONModel3D.StatisticalMechanics.Stiffness.Walk.Phase
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! The energy of the potential of a nonnegative source on a shell far outside its
source, continuity/variable.md (2). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Shell

open MeasureTheory
open Color (IsAligned)
open Mark (Axes)
open Walk (speed push pot)
open Stiffness.Compact (Source bulk Moments Energy conductance)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped ENNReal

variable {N : ℕ+} {β t : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)} {n : ℕ}

theorem goal_eq (R l : ℕ) : goal R l = ENNReal.ofReal (R * ((R:ℝ) / l) ^ (1/100 : ℝ)) := rfl

theorem inv_le_goal {R l : ℕ} (hR : 1 ≤ R) (hl : R ≤ l) :
    (l:ℝ)⁻¹ ≤ R * ((R:ℝ) / l) ^ (1/100 : ℝ) := by
  have hR1 : (1:ℝ) ≤ R := by exact_mod_cast hR
  obtain ⟨h1, h2⟩ := ratio_mem hR hl
  calc (l:ℝ)⁻¹ ≤ (R:ℝ) / l := by
        rw [inv_eq_one_div]
        exact div_le_div_of_nonneg_right hR1 (Nat.cast_nonneg l)
    _ = ((R:ℝ) / l) ^ (1:ℝ) := (Real.rpow_one _).symm
    _ ≤ ((R:ℝ) / l) ^ (1/100 : ℝ) := Real.rpow_le_rpow_of_exponent_ge h1 h2 (by norm_num)
    _ ≤ _ := le_mul_of_one_le_left (Real.rpow_nonneg h1.le _) hR1

/-- The energy between the radii l / 2 and 3 l. -/
theorem exists_ring_even (hβ : 0 < β) (hν : IsPhase β ν) (ha : IsAligned E ν) (hm : Moments β E ν)
    (he : Energy β E ν) (hs : Span.HasSpan β E ν n) (hr : Retain.HasRetainedSet β E ν t) (L₀ : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℕ, 1 ≤ R → ∀ Q g, Source L₀ R Q g → (∀ x, 0 ≤ g x) →
      ∀ l : ℕ, 8 * (L₀ + 1) * R ≤ l → (l:ℝ) ≤ 2 * (R:ℝ) ^ (31/10 : ℝ) → ∀ F : Finset LatticeBond,
        (∀ e ∈ F, ∀ x, x = e.1 ∨ x = target e → (l:ℝ) / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 3 * l) →
          ∑ e ∈ F, ∫ σ, conductance β E e σ *
            (bulk β E R Q g (target e) σ - bulk β E R Q g e.1 σ) ^ 2 ∂ν.toMeasure ≤
              C * (R * ((R:ℝ) / l) ^ (1/100 : ℝ)) := by
  obtain ⟨K, hcut⟩ := exists_cutoff
  obtain ⟨C₁, hC₁, h1⟩ := exists_stir hβ hν ha hm he hs hr L₀ K
  obtain ⟨C₂, hC₂, h2⟩ := exists_source hβ hν ha hm L₀
  refine ⟨C₁.toReal + 2 * (1728 * (|K| * C₂)), by positivity, fun R hR Q g hg h0 l hl hl' F hF => ?_⟩
  have hRl : R ≤ l := le_trans (Nat.le_mul_of_pos_left R (by positivity)) hl
  have hl1 : 1 ≤ l := hR.trans hRl
  have hl0 : (0:ℝ) < l := by exact_mod_cast hl1
  have hR0 : (R:ℝ) ≠ 0 := by exact_mod_cast (by omega : R ≠ 0)
  obtain ⟨φ, hφ, hφ0, hφ1, hφ2⟩ := hcut l hl1
  let S := box (4 * l)
  let T := box (6 * l)
  let G : ℝ := R * ((R:ℝ) / l) ^ (1/100 : ℝ)
  have hG : 0 ≤ G := by positivity
  have hφS (x : Site) (hx : x ∉ S) : φ x = 0 := by
    by_contra hn
    refine hx ((Pressure.box_mem_iff _ _).mpr fun i => abs_le.mp ?_)
    exact_mod_cast (norm_coordinate x i).trans (hφ1 x hn).2
  have hST : ∀ x ∈ S, x ∈ T ∧ ∀ k : Fin 3, x - Pi.single k 1 ∈ T := fun x hx => by
    refine inside hl1 x ((Pressure.box_mem_iff _ _).mpr fun i => ?_)
    have := (Pressure.box_mem_iff _ _).mp hx i
    push_cast at this ⊢
    omega
  have hcutE := energy_cut (Q := Q) (S := S) (T := T) (Walk.walks hβ hν ha) hβ (Walk.ae_inner hβ hν ha) hR0 h0
    (fun y _ => hg.bound y) hST hφ0 hφS
  -- the shell
  have h3 : ∑ e ∈ F, ∫ σ, conductance β E e σ *
      (bulk β E R Q g (target e) σ - bulk β E R Q g e.1 σ) ^ 2 ∂ν.toMeasure ≤
        ∑ e ∈ T ×ˢ (Finset.univ : Finset (Fin 3)), ∫ σ, kept β R E Q g φ e σ ∂ν.toMeasure := by
    have h4 (e : LatticeBond) (he : e ∈ F) : ∫ σ, conductance β E e σ *
        (bulk β E R Q g (target e) σ - bulk β E R Q g e.1 σ) ^ 2 ∂ν.toMeasure =
          ∫ σ, kept β R E Q g φ e σ ∂ν.toMeasure := by
      refine integral_congr_ae (.of_forall fun σ => ?_)
      have h5 := hF e he e.1 (.inl rfl)
      have h6 := hF e he (target e) (.inr rfl)
      dsimp only
      rw [kept, hφ2 _ h5.1 h5.2, hφ2 _ h6.1 h6.2, one_mul, one_mul, (rate_bond β E e σ).1,
        add_comm (Walk.rate β E (target e) e.1 σ)]
      rfl
    rw [Finset.sum_congr rfl h4]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun e he => ?_) fun e _ _ =>
      integral_nonneg fun σ => ?_
    · refine Finset.mem_product.mpr ⟨(Pressure.box_mem_iff _ _).mpr fun i => abs_le.mp ?_,
        Finset.mem_univ _⟩
      have h5 : |(e.1 i : ℝ)| ≤ ((6 * l : ℕ) : ℝ) := (norm_coordinate e.1 i).trans
        ((hF e he e.1 (.inl rfl)).2.trans (by push_cast; linarith))
      exact_mod_cast h5
    · exact mul_nonneg (add_nonneg (mul_nonneg (hφ0 _) (rate_mem hβ.le E _ _ σ).1)
        (mul_nonneg (hφ0 _) (rate_mem hβ.le E _ _ σ).1)) (sq_nonneg _)
  -- the change of the cutoff
  have h4 : ∫ σ, ∑ e ∈ T ×ˢ (Finset.univ : Finset (Fin 3)), stir β R E Q g φ e σ ∂ν.toMeasure ≤
      C₁.toReal * G := by
    refine (le_abs_self _).trans ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp ?_)
    rw [← Real.eNorm_eq_ofReal_abs]
    refine (eNorm_integral_le_lintegral_eNorm _).trans ((h1 R hR Q g hg l hRl hl' φ hφ
      fun x hx => (hφ1 x hx).2).trans (le_of_eq ?_))
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hC₁, goal_eq]
  -- the source
  have h5 : ∑ x ∈ S, φ x * ∫ σ, speed β E x σ * push β R E Q g x σ * pot β R E Q g x σ
      ∂ν.toMeasure ≤ 1728 * (|K| * C₂) * G := by
    have h6 (x : Site) (_ : x ∈ S) : φ x * ∫ σ, speed β E x σ * push β R E Q g x σ *
        pot β R E Q g x σ ∂ν.toMeasure ≤ |K| * (C₂ * ((l:ℝ)⁻¹) ^ 4) := by
      by_cases hx : φ x = 0
      · rw [hx, zero_mul]
        positivity
      have h7 : ∀ y ∈ Q, (l:ℝ) / 8 ≤ dist x y := fun y hy => by
        have a1 : ‖y‖ ≤ L₀ * R := by
          refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
          have := abs_le.mpr ((Pressure.box_mem_iff _ _).mp (hg.inside hy) i)
          rw [Int.norm_eq_abs]
          exact_mod_cast this
        have a2 : 8 * ((L₀:ℝ) + 1) * R ≤ l := by exact_mod_cast hl
        have a3 : (0:ℝ) ≤ R := Nat.cast_nonneg R
        have a4 := (hφ1 x hx).1
        have a5 := norm_sub_norm_le x y
        rw [dist_eq_norm]
        nlinarith
      have h8 : φ x ≤ |K| := (le_abs_self _).trans ((hφ.bound x).trans (le_abs_self K))
      exact mul_le_mul h8 (h2 R hR Q g hg h0 l hl1 x h7) (integral_nonneg fun σ => mul_nonneg
        (mul_nonneg (Walk.speed_nonneg hβ.le E x σ) (Walk.push_nonneg β R E Q g x σ))
          (Walk.pot_nonneg hβ.le h0 R E x σ)) (abs_nonneg _)
    have h7 : (S.card : ℝ) ≤ 1728 * l ^ 3 := by
      have := card_box_le (l := 4 * l) (by omega)
      have h8 : S.card ≤ 1728 * l ^ 3 := this.trans_eq (by ring)
      exact_mod_cast h8
    refine (Finset.sum_le_card_nsmul _ _ _ h6).trans ?_
    rw [nsmul_eq_mul]
    calc _ ≤ 1728 * (l:ℝ) ^ 3 * (|K| * (C₂ * ((l:ℝ)⁻¹) ^ 4)) :=
          mul_le_mul_of_nonneg_right h7 (by positivity)
      _ = 1728 * (|K| * C₂) * (l:ℝ)⁻¹ := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (inv_le_goal hR hRl) (by positivity)
  calc _ ≤ _ := h3.trans hcutE
    _ ≤ C₁.toReal * G + 2 * (1728 * (|K| * C₂) * G) :=
        add_le_add h4 (mul_le_mul_of_nonneg_left h5 zero_le_two)
    _ = _ := by ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Shell
end
