module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Flag.Draw
import Mathlib.Tactic

/-! Continuity of a mark test after averaging its finitely many
outcomes. The event itself may be any function of the marked set. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Flag

variable {N : ℕ+} {Λ : Finset Site} {β : ℝ} {F : Finset Bond → ℝ}

theorem axis_of_mem (a : Fin N) (σ : Pattern N Λ) {x : Site} (hx : x ∈ Λ) :
    axis a σ x = (σ ⟨x,hx⟩).val a := dite_eq_left hx

theorem axis_of_notMem (a : Fin N) (σ : Pattern N Λ) {x : Site} (hx : x ∉ Λ) :
    axis a σ x = 0 := dite_eq_right hx

theorem continuous_axis (a : Fin N) (Λ : Finset Site) (x : Site) :
    Continuous (fun σ : Pattern N Λ => axis a σ x) := by
  by_cases hx : x ∈ Λ
  · simp only [axis_of_mem _ _ hx]
    fun_prop
  simp only [axis_of_notMem _ _ hx]
  exact continuous_const

theorem continuous_prob (β : ℝ) (e : Bond) :
    Continuous (fun t : Site → ℝ => prob β t e) := by
  unfold prob
  fun_prop

theorem continuous_weight_of (β : ℝ) (B A : Finset Bond) :
    Continuous (fun t : Site → ℝ => weight β B t A) := by
  refine continuous_finsetProd _ fun e _ => ?_
  by_cases he : e ∈ A
  · simp only [ite_eq_left he]
    exact continuous_prob β e
  simp only [ite_eq_right he]
  exact continuous_const.sub (continuous_prob β e)

theorem continuous_weight_on (β : ℝ) (a : Fin N) (Λ : Finset Site) (B A : Finset Bond) :
    Continuous (fun σ : Pattern N Λ => weight β B (axis a σ) A) :=
  (continuous_weight_of β B A).comp (continuous_pi (continuous_axis a Λ))

theorem continuous_weight (β : ℝ) (a : Fin N) (Λ : Finset Site) (A : Finset Bond) :
    Continuous (fun σ : Pattern N Λ => weight β (bonds Λ) (axis a σ) A) :=
  continuous_weight_on β a Λ (bonds Λ) A

theorem continuous_draw_of (β : ℝ) (B : Finset Bond) (F : Finset Bond → ℝ) :
    Continuous (fun t : Site → ℝ => draw β B t F) :=
  continuous_finsetSum _ fun A _ => (continuous_weight_of β B A).mul continuous_const

theorem continuous_draw (β : ℝ) (a : Fin N) (Λ : Finset Site) (B : Finset Bond)
    (F : Finset Bond → ℝ) :
    Continuous (fun σ : Pattern N Λ => draw β B (axis a σ) F) :=
  (continuous_draw_of β B F).comp (continuous_pi (continuous_axis a Λ))

theorem continuous_test (β : ℝ) (a : Fin N) (Λ : Finset Site) (F : Finset Bond → ℝ) :
    Continuous (test β a Λ F) := continuous_draw β a Λ (bonds Λ) F

theorem continuous_reach (β : ℝ) (a : Fin N) (r : ℕ) (x : Site) :
    Continuous (reach β a r x) := continuous_test β a (box r) (arm x (Wire.wall r))

theorem test_nonneg (hβ : 0 ≤ β) (a : Fin N) (σ : Pattern N Λ)
    (h : ∀ A ⊆ bonds Λ, 0 ≤ F A) : 0 ≤ test β a Λ F σ := draw_nonneg hβ h

theorem test_le_one (hβ : 0 ≤ β) (a : Fin N) (σ : Pattern N Λ)
    (h : ∀ A ⊆ bonds Λ, F A ≤ 1) : test β a Λ F σ ≤ 1 := draw_le_one hβ h

theorem reach_nonneg (hβ : 0 ≤ β) (a : Fin N) (r : ℕ) (x : Site) (σ : Pattern N (box r)) :
    0 ≤ reach β a r x σ := draw_nonneg hβ fun _ _ => arm_nonneg ..

theorem reach_le_one (hβ : 0 ≤ β) (a : Fin N) (r : ℕ) (x : Site) (σ : Pattern N (box r)) :
    reach β a r x σ ≤ 1 := draw_le_one hβ fun _ _ => arm_le_one ..

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Flag
