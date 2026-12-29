module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Clamp.Inner.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Clamp.Inner.Sites.Forecast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Stability of the regularized outer coefficient in the actual spin law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Clamp.Inner.Magnetic

open MeasureTheory UniqueCFT.Entropy
open Equator.Plane (block)
open Equator.Plane.Bridge (Config)
open Entry (Head Rim head rim)
open Recovery.Block.Variation (cell cells integrable_select measurable_cell)
open scoped Matrix.Norms.L2Operator

local notation "Word" => UniqueCFT.Entropy.Pattern

variable (ν : ProbabilityMeasure Config) {A C B D : Finset Sweep.Site} (k : ℕ)

private theorem integral_finite {E : Type} [Fintype E] [MeasurableSpace E]
    [MeasurableSingletonClass E] {q : Config → E} (hq : Measurable q) (f : E → ℝ) :
    (∫ σ, f (q σ) ∂ν.toMeasure) = ∑ e, ν.toMeasure.real (cell q e) * f e := by
  have hi : Integrable (fun σ => f (q σ)) ν.toMeasure :=
    integrable_select hq (G := fun e _ => f e) (fun _ => integrable_const _)
  rw [cells hq hi]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [setIntegral_congr_fun (measurable_cell hq e) (fun σ (hs : q σ = e) => congrArg f hs),
    setIntegral_const,smul_eq_mul]

private theorem readout_sum (f : Head A C k → Rim C B k × Rim B D k → ℝ) :
    (∫ σ, f (head A C k σ) (Sites.outside C B D k σ) ∂ν.toMeasure) =
      ∑ s, ∑ w, Sites.table ν A C B D k w s * f w s := by
  let q := fun σ => (head A C k σ,Sites.outside C B D k σ)
  have hq : Measurable q := (Entry.measurable_head _ _ _).prodMk (Sites.measurable_outside _ _ _ _)
  rw [integral_finite ν hq (fun e => f e.1 e.2),Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun w _ => ?_
  congr 2
  ext σ
  simp only [q,cell,Set.mem_ofPred_eq,Prod.mk.injEq,Set.mem_inter_iff]

set_option maxHeartbeats 600000 in
theorem error {I : Type} [Fintype I] [DecidableEq I]
    (a : Head A C k → I) {r : ℝ} (hr : 0 < r)
    {T : Matrix (Word (block k A)) (Word (block k A)) ℂ} (hT : ‖T‖ ≤ 1)
    {g h g' h' : Signal (Word (block k A)) (Rim A C k) (Rim C B k) (Rim B D k)}
    (hh : ∀ w s, ‖h w s‖ ≤ 1) (hg' : ∀ w s, ‖g' w s‖ ≤ 1) (hh' : ∀ w s, ‖h' w s‖ ≤ 1) :
    let p := Sites.table ν A C B D k
    (∫ σ, ‖coefficient (massZ p) p T g h (rim B D k σ) -
      coefficient (massZ p) (regularized p a r) T g' h' (rim B D k σ)‖ ∂ν.toMeasure) ≤
      Real.sqrt (∫ σ, ‖g (head A C k σ) (Sites.outside C B D k σ) -
        g' (head A C k σ) (Sites.outside C B D k σ)‖ ^ 2 ∂ν.toMeasure) +
      Real.sqrt (∫ σ, ‖h (head A C k σ) (Sites.outside C B D k σ) -
        h' (head A C k σ) (Sites.outside C B D k σ)‖ ^ 2 ∂ν.toMeasure) +
      2 * Real.sqrt (tvLeft p a + r * Fintype.card I) := by
  let p := Sites.table ν A C B D k
  let q := regularized p a r
  let c (G H : Signal (Word (block k A)) (Rim A C k) (Rim C B k) (Rim B D k)) :=
    coefficient (massZ p) p T G H
  let c' := coefficient (massZ p) q T g' h'
  have hp : ∀ w s, 0 ≤ p w s := Sites.table_nonneg ν k
  have ht : ∑ s, ∑ w, p w s = 1 := Sites.table_total ν A C B D k
  have hm (z : Rim B D k) : ν.toMeasure.real (cell (rim B D k) z) = massZ p z :=
    (Sites.massZ_cell ν k z).symm
  dsimp only
  rw [integral_finite ν (Entry.measurable_rim B D k)
    (fun z => ‖c g h z-c' z‖),readout_sum ν k (fun w s => ‖g w s-g' w s‖^2),
    readout_sum ν k (fun w s => ‖h w s-h' w s‖^2)]
  simp only [hm]
  calc
    _ ≤ ∑ z, massZ p z * (‖c g h z-c g' h' z‖ + ‖c g' h' z-c' z‖) := by
      refine Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
        (norm_sub_le_norm_sub_add_norm_sub _ _ _) ?_
      exact Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun w _ => hp w (y,z)
    _ ≤ _ := by
      simp only [mul_add,Finset.sum_add_distrib]
      exact add_le_add (coefficient_readout_error hp ht hT hg' hh)
        (coefficient_error hp ht a hr hT hg' hh')

set_option maxHeartbeats 600000 in
theorem error_le {I : Type} [Fintype I] [DecidableEq I]
    (a : Head A C k → I) {r : ℝ} (hr : 0 < r)
    {T : Matrix (Word (block k A)) (Word (block k A)) ℂ} (hT : ‖T‖ ≤ 1)
    {g h g' h' : Signal (Word (block k A)) (Rim A C k) (Rim C B k) (Rim B D k)}
    (hh : ∀ w s, ‖h w s‖ ≤ 1) (hg' : ∀ w s, ‖g' w s‖ ≤ 1) (hh' : ∀ w s, ‖h' w s‖ ≤ 1)
    {δ : ℝ}
    (hEg : (∫ σ, ‖g (head A C k σ) (Sites.outside C B D k σ) -
        g' (head A C k σ) (Sites.outside C B D k σ)‖ ^ 2 ∂ν.toMeasure) ≤ δ)
    (hEh : (∫ σ, ‖h (head A C k σ) (Sites.outside C B D k σ) -
        h' (head A C k σ) (Sites.outside C B D k σ)‖ ^ 2 ∂ν.toMeasure) ≤ δ)
    (htv : tvLeft (Sites.table ν A C B D k) a ≤ δ) (hcard : r * Fintype.card I ≤ δ) :
    let p := Sites.table ν A C B D k
    (∫ σ, ‖coefficient (massZ p) p T g h (rim B D k σ) -
      coefficient (massZ p) (regularized p a r) T g' h' (rim B D k σ)‖ ∂ν.toMeasure) ≤
      6 * Real.sqrt δ := by
  have hδ := (mul_nonneg hr.le (Nat.cast_nonneg (Fintype.card I))).trans hcard
  have hreg : Real.sqrt (tvLeft (Sites.table ν A C B D k) a + r * Fintype.card I) ≤
      2 * Real.sqrt δ := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt hδ]
    linarith only [htv,hcard,hδ]
  refine (error ν k a hr hT hh hg' hh').trans ?_
  linarith only [Real.sqrt_le_sqrt hEg,Real.sqrt_le_sqrt hEh,hreg]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Clamp.Inner.Magnetic
end
