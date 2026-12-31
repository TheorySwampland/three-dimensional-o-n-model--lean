module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Locality.Weight
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Estimate the norm by summing the prices of all supports
through a fixed root. The choice of support price includes all
weights already present in the activity norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

variable {X Y V W : Type*} [NormedAddCommGroup V] [NormedAddCommGroup W]

structure Family (X V : Type*) [NormedAddCommGroup V] where
  active : Finset (Finset X)
  cost : V → Finset X → ℝ
  nonneg : ∀ v i, 0 ≤ cost v i
  root : ∀ v x, ∑ i ∈ active with x ∈ i, cost v i ≤ ‖v‖
  bound : ∀ v B, 0 ≤ B → (∀ x, ∑ i ∈ active with x ∈ i, cost v i ≤ B) → ‖v‖ ≤ B

namespace Family

variable (f : Family X V)

def block (H : Finset X) := f.active.filter fun i => ∃ x ∈ H, x ∈ i

theorem budget (H : Finset X) (v : V) :
    ∑ i ∈ f.block H, f.cost v i ≤ H.card * ‖v‖ := by
  refine le_trans (b := ∑ x ∈ H, ∑ i ∈ f.active with x ∈ i, f.cost v i) ?_ ?_
  · simp only [block,sum_filter]
    conv_rhs => rw [Finset.sum_comm]
    refine sum_le_sum fun i _ => ?_
    split_ifs with hi
    · obtain ⟨x,hx,he⟩ := hi
      refine le_trans ?_ (single_le_sum (f := fun x => if x ∈ i then f.cost v i else 0)
        (fun _ _ => ite_nonneg (f.nonneg _ _) le_rfl) hx)
      rw [ite_eq_left he]
    exact sum_nonneg fun _ _ => ite_nonneg (f.nonneg _ _) le_rfl
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (s := H) (fun x _ => f.root v x)

end Family

def height (r : X → ℝ) (i : Finset X) := if h : i.Nonempty then i.sup' h r else 0

theorem height_le (r : X → ℝ) (s : Y → ℝ) {i : Finset X} {j : Finset Y}
    (hj : j.Nonempty) (h : ∀ y ∈ j, ∃ x ∈ i, s y - r x ≤ log 2) :
    exp (height s j) ≤ 2 * exp (height r i) := by
  obtain ⟨y,hy,he⟩ := exists_mem_eq_sup' hj s
  obtain ⟨x,hx,hxy⟩ := h y hy
  have hi : i.Nonempty := ⟨x,hx⟩
  rw [← div_le_iff₀ (exp_pos _),← exp_sub,← Real.le_log_iff_exp_le (by norm_num : (0:ℝ) < 2),
    height,height,dite_eq_left hj,dite_eq_left hi,he]
  exact (sub_le_sub_left (le_sup' r hx) _).trans hxy

def Family.Weights [NormedSpace ℝ V] (f : Family X V) (P : V ≃L[ℝ] V) (r : X → ℝ) : Prop :=
  ∀ v i, i ∈ f.active → f.cost (P v) i = exp (height r i) * f.cost v i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
