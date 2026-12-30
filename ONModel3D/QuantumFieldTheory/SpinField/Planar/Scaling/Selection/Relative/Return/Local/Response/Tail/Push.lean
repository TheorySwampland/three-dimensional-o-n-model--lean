module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Tail.Flow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Tail.Room
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! A small push along one axis moves far points into a compact region and keeps the
denominators of the near points close to one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response

open UniqueCFT.Rigidity.Ward (Kernel WardLaw Joint Position)
open UniqueCFT.Rigidity.Profile (Config separation place)
open Finset Set
open scoped Matrix

variable {ι E V : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A direction along the first axis with a chosen sign. -/
def push (β : ℝ) (z : Position) : Position := Pi.single 0 (if 0 ≤ z 0 then β else -β)

theorem push_pair (β : ℝ) (z x : Position) : push β z ⬝ᵥ x = (if 0 ≤ z 0 then β else -β)*x 0 := by
  rw [push,single_dotProduct]

theorem push_square (β : ℝ) (z : Position) : push β z ⬝ᵥ push β z = β^2 := by
  rw [push_pair,push,Pi.single_eq_same]
  split <;> ring

theorem push_far {β : ℝ} (hβ : 0 < β) (z : Position) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    1 ≤ factor (push β z) z t ∧ 1+β^2*(z ⬝ᵥ z) ≤ factor (push β z) z 1 ∧
      factor (push β z) z 1 ≤ 2*(1+β^2*(z ⬝ᵥ z)) := by
  have hz : 0 ≤ z ⬝ᵥ z := (sq_nonneg _).trans (entry_square z 0)
  have h₁ : push β z ⬝ᵥ z = β*|z 0| := by
    rw [push_pair]
    split
    · next h => rw [abs_of_nonneg h]
    · next h => rw [abs_of_neg (not_le.mp h)]; ring
  have h₂ : 0 ≤ β*|z 0| := by positivity
  have h₃ : 2*(β*|z 0|) ≤ 1+β^2*(z ⬝ᵥ z) := by
    have h₄ := entry_square z 0
    have h₅ : 0 ≤ (β*|z 0|-1)^2 := sq_nonneg _
    have h₆ : (β*|z 0|)^2 ≤ β^2*(z ⬝ᵥ z) := by
      rw [mul_pow,sq_abs]
      exact mul_le_mul_of_nonneg_left h₄ (sq_nonneg β)
    linarith
  have h₄ : 0 ≤ β^2*(z ⬝ᵥ z) := by positivity
  simp only [factor,h₁,push_square]
  refine ⟨?_,by linarith,by linarith⟩
  have h₅ : 0 ≤ 2*t*(β*|z 0|) := mul_nonneg (mul_nonneg two_pos.le ht.1) h₂
  have h₆ : 0 ≤ t^2*β^2*(z ⬝ᵥ z) := by positivity
  linarith

theorem push_near {β M : ℝ} (hM : 0 ≤ M) (hβ : β = 1/(4*(1+M))) (z x : Position)
    (hx : x ⬝ᵥ x ≤ M) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    1/2 ≤ factor (push β z) x t ∧ factor (push β z) x t ≤ 2 := by
  have hβ₀ : 0 < β := by rw [hβ]; positivity
  have h₀ : β*(1+M) = 1/4 := by rw [hβ]; field_simp
  have hx₀ : |x 0| ≤ 1+M := abs_le_of_sq_le_sq ((entry_square x 0).trans (hx.trans (by nlinarith))) (by linarith)
  have h₁ : |push β z ⬝ᵥ x| ≤ 1/4 := by
    rw [push_pair,abs_mul]
    have h₂ : |if 0 ≤ z 0 then β else -β| = β := by
      split
      · exact abs_of_pos hβ₀
      · rw [abs_neg,abs_of_pos hβ₀]
    rw [h₂,← h₀]
    exact mul_le_mul_of_nonneg_left hx₀ hβ₀.le
  have h₂ : 0 ≤ x ⬝ᵥ x := (sq_nonneg _).trans (entry_square x 0)
  have h₃ : β^2*(x ⬝ᵥ x) ≤ 1/4 := by
    have h₄ : β ≤ 1/4 := by nlinarith
    have h₅ : β*(x ⬝ᵥ x) ≤ 1/4 := by nlinarith
    nlinarith
  have h₄ : |2*t*(push β z ⬝ᵥ x)| ≤ 1/2 := by
    rw [abs_mul,abs_of_nonneg (mul_nonneg two_pos.le ht.1)]
    nlinarith [abs_nonneg (push β z ⬝ᵥ x),ht.1,ht.2]
  have h₅ : 0 ≤ t^2*β^2*(x ⬝ᵥ x) := by positivity
  have h₆ : t^2*β^2*(x ⬝ᵥ x) ≤ 1/4 := by
    have h₇ : t^2 ≤ 1 := pow_le_one₀ ht.1 ht.2
    rw [mul_assoc]
    exact (mul_le_of_le_one_left (by positivity) h₇).trans h₃
  have h₇ := abs_le.mp h₄
  rw [factor,push_square]
  constructor <;> linarith [h₇.1,h₇.2]

theorem kernel_bound {κ : Type*} [Fintype κ] [DecidableEq κ] [Nontrivial κ] {K : Kernel κ E V}
    (hs : ∀ y ∈ (separation κ).region, Joint K y) {A : Set (Config κ)} (hA : IsCompact A)
    (hr : A ⊆ (separation κ).region) (M : ℝ) : ∃ C ≥ (0:ℝ), ∀ X ∈ A, ∀ w : κ → E, ‖w‖ ≤ M → ‖K X w‖ ≤ C := by
  have hc : ContinuousOn (Function.uncurry K) (A ×ˢ Metric.closedBall 0 M) := fun y hy =>
    ((hs y.1 (hr hy.1)).diff y.2).continuousAt.continuousWithinAt
  obtain ⟨C,hC⟩ := (hA.prod (isCompact_closedBall (0 : κ → E) M)).exists_bound_of_continuousOn hc
  exact ⟨|C|,abs_nonneg _,fun X hX w hw => (hC (X,w) ⟨hX,by rwa [Metric.mem_closedBall,dist_zero_right]⟩).trans
    (le_abs_self C)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response
end
