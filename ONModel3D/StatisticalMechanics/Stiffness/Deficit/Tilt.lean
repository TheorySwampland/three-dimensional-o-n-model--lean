module

public import ONModel3D.StatisticalMechanics.Stiffness.Deficit.Column
public import ONModel3D.StatisticalMechanics.Stiffness.Deficit.Outer
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder.Column
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder.Copy

/-! A column with a site field along the axis. The weight of a rotated column
factorizes over the layers, so its integral is the value of a column with
bounded additional weights. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Deficit

open MeasureTheory PhaseDiagram
open LeeYang hiding source
open FixedCenter.Large.Charge hiding act
open FixedCenter.Large.Cylinder (total total_eq total_zero source sink integral_curry edge edge_zero)
open LayerBridge.Capacity (exchange)
open Slab (act continuous_act pinned pinnedMean continuous_joinSpins)
open scoped InnerProductSpace

section Layer

variable {N : ℕ+} {i j : Fin N} {β r : ℝ} {B E : Type} [Fintype B] [Fintype E] {u v : E → B}
  {n : ℕ} {w : Fin (n + 1) × B → ℝ}


/-- The site field of one layer, with the value zero above the column. -/
def rowField (w : Fin (n + 1) × B → ℝ) (k : ℕ) (b : B) : ℝ :=
  if hk : k < n + 1 then w (⟨k, hk⟩, b) else 0

/-- The potential of the site field of one layer. -/
def rowPotential (i : Fin N) (w : Fin (n + 1) × B → ℝ) (k : ℕ) : C(B → Spin N, ℝ) :=
  ⟨fun x => ∑ b, rowField w k b * (x b).val i, continuous_finsetSum _ fun b _ =>
    continuous_const.mul ((EuclideanSpace.proj i).continuous.comp
      (continuous_subtypeVal.comp (continuous_apply b)))⟩

theorem abs_rowPotential_le (hw : ∀ x, 0 ≤ w x) (k : ℕ) (x : B → Spin N) :
    |rowPotential i w k x| ≤ ∑ b, rowField w k b := by
  have h0 (b : B) : 0 ≤ rowField w k b := by
    unfold rowField
    split_ifs
    · exact hw _
    · exact le_rfl
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [abs_mul, abs_of_nonneg (h0 b)]
  exact mul_le_of_le_one_right (h0 b) (ExternalField.Decay.abs_coord_le b i x)

theorem sum_rowField : ∑ k ∈ Finset.range (n + 1), ∑ b, rowField w k b = ∑ x, w x := by
  rw [Finset.sum_range, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b _ => ?_
  rw [rowField, dite_eq_left k.isLt]

/-- The rotation on the bonds between the layers. -/
def steps (E B : Type) (n : ℕ) (r : ℝ) : (Fin (n + 1) × E) ⊕ (Fin n × B) → ℝ :=
  Sum.elim (fun _ => 0) fun _ => r

/-- The weight of the column factorizes over the layers. -/
theorem exp_column (hij : i ≠ j) (β r : ℝ) (w : Fin (n + 1) × B → ℝ)
    (ζ : Fin (n + 1) × B → Spin N) :
    Complex.exp (total i j (source u n) (sink v n) (fun _ => β) (steps E B n r) ζ +
        ((∑ x, w x * (ζ x).val i : ℝ) : ℂ)) =
      (∏ k : Fin (n + 1), (layerFactor β u v (rowPotential i w k) (Function.curry ζ k) : ℂ)) *
        ∏ k : Fin n, Complex.exp (exponent β (fun _ => (plane hij).turn) (fun _ => (r : ℂ))
          (Function.curry ζ k.castSucc, Function.curry ζ k.succ)) := by
  have h1 (k : Fin (n + 1)) : (layerFactor β u v (rowPotential i w k) (Function.curry ζ k) : ℂ) =
      Complex.exp ((∑ e, (β : ℂ) * edge i j 0 (ζ (k, u e)) (ζ (k, v e))) +
        ((∑ b, w (k, b) * (ζ (k, b)).val i : ℝ) : ℂ)) := by
    have h2 : rowPotential i w k (Function.curry ζ k) = ∑ b, w (k, b) * (ζ (k, b)).val i := by
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [rowField, dite_eq_left k.isLt]
      rfl
    rw [layerFactor, h2, Complex.ofReal_exp, Complex.ofReal_add, bondPotential_apply]
    congr 2
    simp only [edge_zero, Function.curry]
    push_cast
    rw [Finset.mul_sum]
  have h2 (k : Fin n) : exponent β (fun _ : B => (plane hij).turn) (fun _ => (r : ℂ))
      (Function.curry ζ k.castSucc, Function.curry ζ k.succ) =
        ∑ b, (β : ℂ) * edge i j r (ζ (k.castSucc, b)) (ζ (k.succ, b)) := by
    simp only [edge_eq_link hij]
    exact Finset.mul_sum _ _ _
  simp only [h1, h2]
  rw [← Complex.exp_sum, ← Complex.exp_sum, ← Complex.exp_add]
  congr 1
  simp only [total, Fintype.sum_sum_type, Fintype.sum_prod_type, source, sink, steps, Sum.elim_inl,
    Sum.elim_inr, Finset.sum_add_distrib]
  push_cast
  ring

theorem integral_column (hij : i ≠ j) (β r : ℝ) (w : Fin (n + 1) × B → ℝ) :
    (∫ ζ, Complex.exp (total i j (source u n) (sink v n) (fun _ => β) (steps E B n r) ζ +
      ((∑ x, w x * (ζ x).val i : ℝ) : ℂ)) ∂prior (Fin (n + 1) × B) N) =
        columnValue hij β r u v (rowPotential i w) n := by
  simp only [exp_column hij]
  exact integral_curry fun σ : Fin (n + 1) → B → Spin N =>
    (∏ k : Fin (n + 1), (layerFactor β u v (rowPotential i w k) (σ k) : ℂ)) *
      ∏ k : Fin n, Complex.exp (exponent β (fun _ => (plane hij).turn) (fun _ => (r : ℂ))
        (σ k.castSucc, σ k.succ))

theorem columnValue_zero (hij : i ≠ j) (β : ℝ) (W : ℕ → C(B → Spin N, ℝ)) (n : ℕ) :
    columnValue hij β 0 u v W n = (columnWeight β u v W n : ℂ) := by
  rw [columnValue, columnWeight, ← integral_complex_ofReal]
  refine congrArg _ (funext fun σ => ?_)
  push_cast
  refine congrArg _ (Finset.prod_congr rfl fun k _ => congrArg _ ?_)
  change (β : ℂ) * ∑ b, (plane hij).turn.link ((0:ℝ) : ℂ) _ _ = _
  simp only [Complex.ofReal_zero, Turn.link_zero, coupling]
  push_cast
  rfl

end Layer

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Deficit
end
