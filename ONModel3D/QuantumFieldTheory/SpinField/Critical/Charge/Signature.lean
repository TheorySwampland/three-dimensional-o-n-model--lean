module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.LinearCombination

/-! A coordinate-free two-vector test for the one-positive-direction
bound on symmetric matrices. It survives entrywise limits, including
singular limits with vanishing rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge

open Matrix Filter
open scoped Topology

variable {ι : Type} [Fintype ι] {A B : Matrix ι ι ℝ}

def form (A : Matrix ι ι ℝ) (x y : ι → ℝ) := x ⬝ᵥ A *ᵥ y

def OnePositive (A : Matrix ι ι ℝ) : Prop :=
  ∀ x : ι → ℝ, 0 < form A x x → ∀ y, form A x x * form A y y ≤ (form A x y)^2

theorem form_symm (ha : A.IsSymm) (x y : ι → ℝ) : form A x y = form A y x := by
  rw [form,form,dotProduct_mulVec,← mulVec_transpose,ha.eq,dotProduct_comm]

theorem form_sub_smul (ha : A.IsSymm) (x y : ι → ℝ) (r : ℝ) :
    form A (y - r • x) (y - r • x) =
      form A y y - 2*r*form A x y + r^2*form A x x := by
  have he := form_symm ha y x
  unfold form at he ⊢
  rw [mulVec_sub,mulVec_smul,sub_dotProduct,dotProduct_sub,dotProduct_smul,
    smul_dotProduct,dotProduct_sub,dotProduct_smul,he]
  simp only [smul_eq_mul]
  ring

theorem onePositive_of_kernel (ha : A.IsSymm) (L : (ι → ℝ) →ₗ[ℝ] ℝ)
    (h : ∀ x, L x = 0 → form A x x ≤ 0) : OnePositive A := by
  intro x hx y
  have hn : L x ≠ 0 := fun H => hx.not_ge (h x H)
  let r := L y / L x
  have hl : L (y - r • x) = 0 := by
    rw [map_sub,map_smul,smul_eq_mul,show r * L x = L y from div_mul_cancel₀ _ hn,sub_self]
  have hh := h _ hl
  rw [form_sub_smul ha] at hh
  linear_combination (form A x x) * hh + sq_nonneg (form A x y - r * form A x x)

theorem OnePositive.le_div (h : OnePositive A) {a : ι → ℝ} (ha : 0 < form A a a)
    (x : ι → ℝ) : form A x x ≤ form A a x ^ 2 / form A a a := by
  rw [le_div_iff₀ ha,mul_comm]
  exact h _ ha _

theorem OnePositive.restrict {κ : Type} [Fintype κ] {B : Matrix κ κ ℝ}
    (h : OnePositive A) (u : (κ → ℝ) → ι → ℝ)
    (hu : ∀ x y, form B x y = form A (u x) (u y)) : OnePositive B := by
  intro x hx y
  rw [hu] at hx
  rw [hu,hu,hu]
  exact h _ hx _

theorem continuous_form (x y : ι → ℝ) :
    Continuous (fun M : Matrix ι ι ℝ => form M x y) :=
  continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)

theorem onePositive_of_tendsto {α : Type} {l : Filter α} [l.NeBot]
    {M : α → Matrix ι ι ℝ} (hm : Tendsto M l (𝓝 A))
    (h : ∀ᶠ t in l, OnePositive (M t)) : OnePositive A := by
  intro x hx y
  have hf (u v : ι → ℝ) : Tendsto (fun t => form (M t) u v) l (𝓝 (form A u v)) :=
    ((continuous_form u v).tendsto A).comp hm
  apply le_of_tendsto_of_tendsto ((hf x x).mul (hf y y)) ((hf x y).pow 2)
  filter_upwards [h,(hf x x).eventually (lt_mem_nhds hx)] with t ht hx'
  exact ht _ hx' _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge
end
