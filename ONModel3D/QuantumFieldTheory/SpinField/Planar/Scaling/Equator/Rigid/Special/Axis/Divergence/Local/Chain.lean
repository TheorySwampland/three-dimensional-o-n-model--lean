module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Word.Chain.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Sandwich.Real
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Sandwich.Real
import Mathlib.Tactic.Ring

/-! A product of contractions at prescribed imaginary depths, along one
complex ray. On the real line it is a product of translated operators,
and reversing the depths gives the adjoint product. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Local

open Probe (Clock chain increments increments_zero increments_succ)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {C : ℂ → E →L[ℂ] E} {Ω : E} {k : ℕ}

def placed (C : ℂ → E →L[ℂ] E) (B : Fin k → E →L[ℂ] E) (u : Fin k → ℝ) : E →L[ℂ] E :=
  (List.ofFn fun i => C (u i : ℂ) * B i * C (-(u i : ℂ))).prod

/-- The reading of the product from a plane, with depths s i along the ray z. -/
def ray (C : ℂ → E →L[ℂ] E) (Ω : E) (B : Fin k → E →L[ℂ] E) (s : Fin k → ℝ) (z : ℂ) : E :=
  chain C Ω k (fun i => z * (increments s i : ℝ)) B

private theorem increments_scale (y : ℝ) (s : Fin k → ℝ) (i : Fin k) :
    increments (fun j => y * s j) i = y * increments s i := by
  cases k with
  | zero => exact i.elim0
  | succ k =>
    cases i using Fin.cases with
    | zero => rw [increments_zero,increments_zero]
    | succ i => rw [increments_succ,increments_succ,mul_sub]

theorem ray_real (h : Clock C Ω) (B : Fin k → E →L[ℂ] E) (s : Fin k → ℝ) (b y : ℝ) :
    ray C Ω B s y = C ((y*b : ℝ) : ℂ) (placed C B (fun i => y * (s i - b)) Ω) := by
  have hh := Transfer.chain_real_translate h B (fun i => y * (s i - b)) (-(y*b))
  have he : (fun j => y * (s j - b) - -(y*b)) = fun j => y * s j := by funext j; ring
  simp only [he,increments_scale,Complex.ofReal_mul,Complex.ofReal_neg,neg_neg] at hh
  rw [ray,hh,Complex.ofReal_mul]
  simp only [placed,Complex.ofReal_mul]

private theorem list_star (l : List (E →L[ℂ] E)) : star l.prod = ((l.map star).reverse).prod := by
  induction l with
  | nil => simp
  | cons A l ih => rw [List.prod_cons,star_mul,ih,List.map_cons,List.reverse_cons,List.prod_append,
      List.prod_singleton]

private theorem reverse_list {α : Type*} (f : Fin k → α) :
    (List.ofFn f).reverse = List.ofFn fun i => f i.rev := by
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  rw [List.getElem_reverse,List.getElem_ofFn,List.getElem_ofFn]
  congr 1
  apply Fin.ext
  simp only [List.length_ofFn,Fin.val_rev]
  omega

private theorem unit_mul {A D : E →L[ℂ] E} (hA : ‖A‖ ≤ 1) (hD : ‖D‖ ≤ 1) : ‖A * D‖ ≤ 1 :=
  (norm_mul_le _ _).trans ((mul_le_mul hA hD (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))

theorem placed_star (h : Clock C Ω) (B : Fin k → E →L[ℂ] E) (u : Fin k → ℝ) :
    star (placed C B u) = placed C (fun i => star (B i.rev)) (fun i => u i.rev) := by
  have hc (r : ℝ) : star (C (r:ℂ)) = C (-(r:ℂ)) := by
    rw [← h.adjoint (by simp),Complex.conj_ofReal]
  have hc' (r : ℝ) : star (C (-(r:ℂ))) = C (r:ℂ) := by rw [← hc,star_star]
  rw [placed,list_star,List.map_ofFn,reverse_list,placed]
  congr 2
  funext i
  simp only [Function.comp_apply,star_mul,hc,hc',mul_assoc]

theorem placed_bound (h : Clock C Ω) {B : Fin k → E →L[ℂ] E} (hB : ∀ i, ‖B i‖ ≤ 1)
    (u : Fin k → ℝ) : ‖placed C B u‖ ≤ 1 := by
  have hl (l : List (E →L[ℂ] E)) (hl : ∀ A ∈ l, ‖A‖ ≤ 1) : ‖l.prod‖ ≤ 1 := by
    induction l with
    | nil => exact ContinuousLinearMap.norm_id_le
    | cons A l ih =>
      rw [List.prod_cons]
      exact unit_mul (hl A (by simp)) (ih fun A hA => hl A (by simp [hA]))
  refine hl _ fun A hA => ?_
  obtain ⟨i,rfl⟩ := (List.mem_ofFn' _ _).mp hA
  exact unit_mul (unit_mul (h.bound (by simp)) (hB i)) (h.bound (by simp))

variable {B : Fin k → E →L[ℂ] E} {s : Fin k → ℝ}

theorem ray_bound (h : Clock C Ω) (hB : ∀ i, ‖B i‖ ≤ 1) (hs : ∀ i, 0 < increments s i)
    {z : ℂ} (hz : 0 ≤ z.im) : ‖ray C Ω B s z‖ ≤ 1 := by
  refine (h.chain_bound zero_le_one _ B (fun i => ?_) hB).trans_eq (one_pow k)
  simpa [Complex.mul_im] using mul_nonneg hz (hs i).le

theorem ray_continuous (h : Clock C Ω) (B : Fin k → E →L[ℂ] E) (hs : ∀ i, 0 < increments s i) :
    ContinuousOn (ray C Ω B s) {z : ℂ | 0 ≤ z.im} := by
  refine (h.chain_continuous k B).comp (t := {z | ∀ i, 0 ≤ (z i).im})
    (f := fun z : ℂ => fun i => z * (increments s i : ℝ)) (by fun_prop) fun z hz i => ?_
  simpa [Complex.mul_im] using mul_nonneg (show 0 ≤ z.im from hz) (hs i).le

theorem ray_differentiable (h : Clock C Ω) (B : Fin k → E →L[ℂ] E) (hs : ∀ i, 0 < increments s i) :
    DifferentiableOn ℂ (ray C Ω B s) {z : ℂ | 0 < z.im} := by
  refine (h.chain_differentiable k B).comp (t := {z | ∀ i, 0 < (z i).im})
    (f := fun z : ℂ => fun i => z * (increments s i : ℝ)) (by fun_prop) fun z hz i => ?_
  simpa [Complex.mul_im] using mul_pos (show 0 < z.im from hz) (hs i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Local
end
