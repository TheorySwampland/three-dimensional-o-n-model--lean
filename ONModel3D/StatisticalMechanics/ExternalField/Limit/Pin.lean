module

public import ONModel3D.StatisticalMechanics.ExternalField.Limit.Factor
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder.Lock
import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Conditional
import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Jensen

/-! Cost of replacing the inserted spin by the axis when its own field is
strong. The two partition functions differ by the mean deviation of one
spin whose remaining energy has bounded oscillation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.ExternalField.Limit

open MeasureTheory
open PhaseDiagram.Length (pole)
open LayerBridge.Capacity (deviation continuous_deviation lock lock_nonneg mean_deviation
  abs_log_partition_sub_le mean_const_mul)
open scoped InnerProductSpace

variable {N : ℕ+} {β M : ℝ} {Λ : Finset Site} {p : Site} {e : Fin N} {w A : Profile N}

theorem continuous_rest (p : Site) (Λ : Finset Site) : Continuous (rest (N := N) p Λ) :=
  continuous_pi fun _ => continuous_apply _

theorem continuous_tip (p : Site) (Λ : Finset Site) : Continuous (tip (N := N) p Λ) :=
  continuous_apply _

theorem continuous_pinned (β : ℝ) (e : Fin N) (p : Site) (Λ : Finset Site) (w A : Profile N) :
    Continuous (pinned β e p Λ w A) :=
  ((continuous_action _ _ _ _).comp (continuous_rest p Λ)).add
    ((continuous_soleSource _ _).comp (continuous_tip p Λ))

theorem norm_near_le (ξ : Pattern N Λ) : ‖near p (field Λ 0 ξ)‖ ≤ 6 := by
  have h1 (x : Site) : ‖field Λ 0 ξ x‖ ≤ 1 := by
    by_cases hx : x ∈ Λ
    · simp only [field, dite_eq_left hx, norm_eq_of_mem_sphere, le_refl]
    · simp [field, hx]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ =>
    (norm_add_le _ _).trans (add_le_add (h1 _) (h1 _))).trans_eq ?_)
  norm_num

theorem abs_inner_near_le (hβ : 0 ≤ β) (v : SpinSpace N) (ξ : Pattern N Λ) :
    |β * ⟪v, near p (field Λ 0 ξ)⟫_ℝ| ≤ 6 * β * ‖v‖ := by
  rw [abs_mul, abs_of_nonneg hβ]
  have h1 := (abs_real_inner_le_norm v (near p (field Λ 0 ξ))).trans
    (mul_le_mul_of_nonneg_left (norm_near_le ξ) (norm_nonneg v))
  calc
    _ ≤ β * (‖v‖ * 6) := mul_le_mul_of_nonneg_left h1 hβ
    _ = _ := by ring

theorem soleSource_axis (hw : w p = fun j => if j = e then M else 0) (hA : A p = 0) (s : Spin N) :
    soleSource (w p) (A p) s = M * s.val e := by
  simp [soleSource, hw, hA, ite_mul]

theorem rest_eq {σ τ : Pattern N (insert p Λ)} (hp : p ∉ Λ)
    (h : ∀ k, k ≠ ⟨p, Finset.mem_insert_self p Λ⟩ → σ k = τ k) : rest p Λ σ = rest p Λ τ := by
  funext x
  refine h _ fun he => hp ?_
  have h1 : x.val = p := congrArg Subtype.val he
  exact h1 ▸ x.property

theorem pin_bound (hβ : 0 ≤ β) (hp : p ∉ Λ) (hw : w p = fun j => if j = e then M else 0)
    (hA : A p = 0) :
    |pressure β (insert p Λ) w A - (pressure β Λ (w + ramp e (β • count p)) A +
        Real.log (∫ s, Real.exp (M * s.val e) ∂sphereLaw N))| ≤
      6 * β * (Real.exp (12 * β) * lock e M) := by
  let i : ↥(insert p Λ) := ⟨p, Finset.mem_insert_self p Λ⟩
  let H := action β (insert p Λ) w A
  let G := pinned β e p Λ w A
  have hH : Continuous H := continuous_action _ _ _ _
  have hG : Continuous G := continuous_pinned _ _ _ _ _ _
  have eH (σ) : H σ = action β Λ w A (rest p Λ σ) +
      β * ⟪(σ i).val, near p (field Λ 0 (rest p Λ σ))⟫_ℝ + M * (σ i).val e := by
    have h1 := action_insert β hp w A σ
    exact h1.trans (congrArg (_ + ·) (soleSource_axis hw hA (tip p Λ σ)))
  have eG (σ) : G σ = action β Λ w A (rest p Λ σ) +
      β * ⟪pole e, near p (field Λ 0 (rest p Λ σ))⟫_ℝ + M * (σ i).val e := by
    have h1 := pinned_eq β e p Λ w A σ
    exact h1.trans (congrArg (_ + ·) (soleSource_axis hw hA (tip p Λ σ)))
  have hD : Continuous fun σ : Pattern N (insert p Λ) => 6 * β * deviation e (σ i) :=
    continuous_const.mul ((continuous_deviation e).comp (continuous_apply i))
  have hb : 0 ≤ 6 * β := by positivity
  have hdH : LeeYang.mean H (fun σ => deviation e (σ i)) ≤ Real.exp (12 * β) * lock e M := by
    refine mean_deviation hH i e M (12 * β) fun σ τ hs => ?_
    have h1 := abs_inner_near_le (p := p) hβ ((σ i).val - (τ i).val) (rest p Λ τ)
    have h2 : ‖(σ i).val - (τ i).val‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_eq_of_mem_sphere, norm_eq_of_mem_sphere]
      norm_num
    rw [eH, eH, rest_eq hp hs]
    rw [inner_sub_left] at h1
    refine le_trans (le_of_eq (congrArg abs ?_)) (h1.trans ?_)
    · ring
    · nlinarith only [mul_le_mul_of_nonneg_left h2 hb]
  have hdG : LeeYang.mean G (fun σ => deviation e (σ i)) ≤ Real.exp (12 * β) * lock e M := by
    refine mean_deviation hG i e M (12 * β) fun σ τ hs => ?_
    rw [eG, eG, rest_eq hp hs]
    simp only [add_sub_cancel_right, sub_self, abs_zero]
    positivity
  have h1 := log_partition_pinned β e hp w A
  simp only [soleSource_axis hw hA] at h1
  rw [← h1]
  refine abs_log_partition_sub_le hG hH hD (fun σ => ?_) ?_ ?_
  · rw [eH, eG]
    refine le_trans (le_of_eq (congrArg abs ?_))
      (abs_inner_near_le (p := p) hβ ((σ i).val - pole e) (rest p Λ σ))
    rw [inner_sub_left]
    ring
  · rw [mean_const_mul]
    exact mul_le_mul_of_nonneg_left hdG hb
  · rw [mean_const_mul]
    exact mul_le_mul_of_nonneg_left hdH hb

end QFTModel.ONModel3D.StatisticalMechanics.ExternalField.Limit
end
