module

public import ONModel3D.StatisticalMechanics.Susceptibility.Kernel.Lift
public import ONModel3D.StatisticalMechanics.Stiffness.Slab.Limit
import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Mean

/-! The uniform positive-field bound for periodic prisms applies to the cubic tori
after an exact reindexing of vertices. The distance in this bound is the graph
distance of the centered lift. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Kernel

open Filter MeasureTheory PhaseDiagram
open PhaseDiagram.Threshold (Side Cube project)
open FixedCenter.Large (prismMap)
open Stiffness.Slab (kernel torusKernel act)

variable {N : ℕ+} {i j : Fin N} {β h : ℝ} {L : Side}

/-- Reindexing a periodic graph commutes with its homogeneous two-point function. -/
theorem reindex {A B : Type} [Fintype A] [Fintype B] [AddCommGroup A] [AddCommGroup B]
    {p : Site →+ A} {q : Site →+ B} (e : A ≃+ B) (he : ∀ x, e (p x) = q x) (z : A) :
    torusKernel i j β h p z = torusKernel i j β h q (e z) := by
  have hf : (⇑e.toEquiv : A → B) = ⇑e := rfl
  let H := act i Prod.fst (FixedCenter.Large.target p) (fun _ => β) (fun _ => h)
  let G := act i Prod.fst (FixedCenter.Large.target q) (fun _ => β) (fun _ => h)
  have ha (σ : B → Spin N) : H (σ ∘ e) = G σ := by
    unfold H G act
    congr 1
    · unfold LayerBridge.Capacity.exchange
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type, ← e.toEquiv.sum_comp
        (fun z => ∑ d, β * inner ℝ (σ z).val (σ (FixedCenter.Large.target q (z,d))).val)]
      simp only [Function.comp_apply, FixedCenter.Large.target, map_add, he, hf]
    · exact e.toEquiv.sum_comp (fun z => h * (σ z).val i)
  have h1 := integral_spinProduct_reindex e.toEquiv
    (fun σ : A → Spin N => (σ 0).val j * (σ z).val j * Real.exp (H σ))
  have h2 := integral_spinProduct_reindex e.toEquiv (fun σ : A → Spin N => Real.exp (H σ))
  simp only [hf, ha, Function.comp_apply, map_zero] at h1 h2
  exact congrArg₂ (· / ·) h1.symm h2.symm

private def prism (L : Side) : Cube L ≃+ ZMod L.val × ZMod L.val × ZMod L.val where
  toFun z := (z 0, z 1, z 2)
  invFun z := ![z.1, z.2.1, z.2.2]
  left_inv z := by funext k; fin_cases k <;> rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

theorem torus_nonneg (hij : i ≠ j) (hβ : 0 ≤ β) (z : Cube L) :
    0 ≤ torusKernel i j β h (project L) z :=
  Stiffness.Slab.kernel_nonneg hij (fun _ => hβ) _ _

theorem torus_le_one (i j : Fin N) (β h : ℝ) (z : Cube L) :
    torusKernel i j β h (project L) z ≤ 1 := by
  refine LayerBridge.Capacity.mean_le (Stiffness.Slab.continuous_act _ _ _ _ _)
    ((ExternalField.Decay.continuous_coord (0 : Cube L) j).mul
      (ExternalField.Decay.continuous_coord z j)) fun σ => ?_
  refine (le_abs_self _).trans ?_
  rw [Pi.mul_apply, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _)
    (ExternalField.Decay.abs_coord_le z j σ)).trans
    (ExternalField.Decay.abs_coord_le _ _ _)

theorem torus_weighted (hij : i ≠ j) (hβ : 0 ≤ β) (hh : 0 < h) {r : ℝ}
    (hr : 0 ≤ r) (hs : 12 * (β * (Real.exp r - 1)) ≤ h) (L : Side) :
    ∑ z : Cube L, Real.exp (r * ExternalField.length (lift z)) *
      torusKernel i j β h (project L) z ≤ 2 / h := by
  refine le_trans (le_of_eq ?_) (Stiffness.Slab.weighted_sum_le
    (L := L.val) (M := L.val) hij hβ hh hr hs)
  rw [← (prism L).toEquiv.sum_comp (fun z => Real.exp (r * Stiffness.Slab.reach z) *
    torusKernel i j β h (prismMap L.val L.val) z)]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [reindex (q := prismMap L.val L.val) (prism L) (fun _ => rfl),
    ExternalField.length, Fin.sum_univ_three, add_assoc]
  rfl

/-- A common pointwise majorant for every period. -/
theorem torus_decay (hij : i ≠ j) (hβ : 0 < β) (hh : 0 < h) :
    ∃ r : ℝ, 0 < r ∧ ∀ (L : Side) (z : Cube L),
      torusKernel i j β h (project L) z ≤
        2 / h * Real.exp (-(r * ExternalField.length (lift z))) := by
  let r := Real.log (1 + h / (12 * β))
  have hr : 0 < r := Real.log_pos (lt_add_of_pos_right _ (by positivity))
  have hs : 12 * (β * (Real.exp r - 1)) ≤ h := by
    rw [Real.exp_log (by positivity), add_sub_cancel_left]
    exact le_of_eq (by field_simp)
  refine ⟨r, hr, fun L z => ?_⟩
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀' (Real.exp_pos _)]
  exact (Finset.single_le_sum (f := fun y => Real.exp (r * ExternalField.length (lift y)) *
      torusKernel i j β h (project L) y)
    (fun y _ => mul_nonneg (Real.exp_pos _).le (torus_nonneg hij hβ.le y))
    (Finset.mem_univ z)).trans (torus_weighted hij hβ.le hh hr.le hs L)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Kernel
end
