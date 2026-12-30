module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Insertion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Operator.CompleteCodomain

/-! Cut a table into shells of the size of its labels. Each shell belongs to
the space of a smaller width, and the shells add up in a wider space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

open Filter MeasureTheory
open Chart.Phase (paid folded geometric)
open scoped Topology

variable {Ω G V : Type*} [MeasurableSpace Ω] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (cost : Ω → ℝ) (nonneg : ∀ ω, 0 ≤ cost ω) (measurable : Measurable cost)

/-- The labels whose size lies in one unit interval. -/
def InShell (cost : Ω → ℝ) (i : ℕ) (ω : Ω) : Prop := (i:ℝ) ≤ cost ω ∧ cost ω < i+1

/-- Restrict a table to one shell of sizes and improve its width there. -/
def shell (δ : ℝ) (hδ : 0 ≤ δ) (i : ℕ) : Table.Map Ω →L[ℝ] Table.Map Ω := by
  classical
  let F (x : Table.Map Ω) (ω : Ω) : ℝ :=
    if InShell cost i ω then Real.exp (δ * cost ω) * x ω else 0
  have hF (x : Table.Map Ω) (ω : Ω) : ‖F x ω‖ ≤ Real.exp (δ * (i+1)) * ‖x‖ := by
    unfold F
    split_ifs with h
    · rw [norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h.2.le hδ))
        (Table.norm_eval_le x ω) (norm_nonneg _) (Real.exp_pos _).le
    · rw [norm_zero]
      positivity
  have hM (x : Table.Map Ω) : Measurable (F x) := by
    refine Measurable.ite ?_ ((measurable.const_mul δ).exp.mul (Table.measurable x)) measurable_const
    exact (measurableSet_le measurable_const measurable).inter
      (measurableSet_lt measurable measurable_const)
  exact LinearMap.mkContinuous
    { toFun := fun x => Table.ofBound (F x) (hM x) _ (hF x)
      map_add' := fun x y => by
        ext ω
        change F (x+y) ω = F x ω + F y ω
        unfold F
        split_ifs
        · exact mul_add _ _ _
        · exact (add_zero _).symm
      map_smul' := fun a x => by
        ext ω
        change F (a • x) ω = a * F x ω
        unfold F
        split_ifs
        · exact mul_left_comm _ _ _
        · exact (mul_zero _).symm } (Real.exp (δ * (i+1))) fun x =>
    (Table.norm_le (by positivity)).mpr (hF x)

open scoped Classical in
theorem shell_apply (δ : ℝ) (hδ : 0 ≤ δ) (i : ℕ) (x : Table.Map Ω) (ω : Ω) :
    shell cost measurable δ hδ i x ω =
      if InShell cost i ω then Real.exp (δ * cost ω) * x ω else 0 := rfl

/-- One shell of a table which has some room in its width. -/
theorem shell_bound {u v w : ℝ} (hv : v ≤ w) (hu : u ≤ w) (i : ℕ) (x : Table.Map Ω) :
    ‖Table.relax cost nonneg measurable u w (shell cost measurable (w-u) (sub_nonneg.mpr hu) i
      (Table.relax cost nonneg measurable v w x))‖ ≤ Real.exp (-(w-v))^i * ‖x‖ := by
  classical
  refine (Table.norm_le (by positivity)).mpr fun ω => ?_
  rw [Table.relax_apply_of_le _ _ _ hu,shell_apply]
  split_ifs with h
  · rw [Table.relax_apply_of_le _ _ _ hv,norm_mul,norm_mul,norm_mul,
      Real.norm_of_nonneg (Real.exp_pos _).le,Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (Real.exp_pos _).le,← mul_assoc,← mul_assoc,← Real.exp_add]
    refine mul_le_mul ?_ (Table.norm_eval_le x ω) (norm_nonneg _) (by positivity)
    rw [← Real.exp_natCast_mul,← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have := mul_le_mul_of_nonneg_left h.1 (sub_nonneg.mpr hv)
    linarith only [this]
  · rw [mul_zero,norm_zero]
    positivity

/-- The shells of a table add up to the table. -/
theorem shell_sum {u v w : ℝ} (hv : v < w) (hu : u ≤ w) (x : Table.Map Ω) :
    HasSum (fun i => Table.relax cost nonneg measurable u w (shell cost measurable (w-u)
      (sub_nonneg.mpr hu) i (Table.relax cost nonneg measurable v w x)))
      (Table.relax cost nonneg measurable v w x) := by
  classical
  let F := fun i => Table.relax cost nonneg measurable u w (shell cost measurable (w-u)
    (sub_nonneg.mpr hu) i (Table.relax cost nonneg measurable v w x))
  have hq : Real.exp (-(w-v)) < 1 := (Real.exp_lt_exp.mpr (by linarith only [hv])).trans_eq Real.exp_zero
  have hs : Summable F := .of_norm_bounded
    ((summable_geometric_of_lt_one (Real.exp_pos _).le hq).mul_right ‖x‖)
    fun i => shell_bound cost nonneg measurable hv.le hu i x
  have he : ∑' i, F i = Table.relax cost nonneg measurable v w x := by
    ext ω
    have h₁ := (Table.eval ω).hasSum hs.hasSum
    let j := ⌊cost ω⌋₊
    have hj : InShell cost j ω := ⟨Nat.floor_le (nonneg ω),Nat.lt_floor_add_one _⟩
    have h₂ : HasSum (fun i => Table.eval ω (F i)) (Table.eval ω (F j)) := by
      refine hasSum_single j fun i hi => ?_
      change Table.relax cost nonneg measurable u w _ ω = 0
      rw [Table.relax_apply_of_le _ _ _ hu,shell_apply,ite_eq_right,mul_zero]
      intro h
      exact hi ((Nat.floor_eq_iff (nonneg ω)).mpr h).symm
    have h₃ := h₁.unique h₂
    change (∑' i, F i) ω = F j ω at h₃
    rw [h₃]
    change Table.relax cost nonneg measurable u w _ ω = _
    rw [Table.relax_apply_of_le _ _ _ hu,shell_apply,ite_eq_left hj,← mul_assoc,← Real.exp_add]
    rw [show -(w-u) * cost ω + (w-u) * cost ω = 0 by ring,Real.exp_zero,one_mul]
  exact (hs.hasSum_iff.mpr he : HasSum F _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
