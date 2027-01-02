module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Weight
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Normalize at a time where at least half the weighted supremum is visible. The translated sequence is controlled by the same symmetric weight at the new origin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Laurent

open Filter
open Exterior (Rated weight weight_pos)
open scoped Topology

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ι : Type*} {σ : ι → ℤ} {A : ι → E →L[ℝ] V}
    {γ ρ R B C : ℝ} {Y : ℤ → E} {Z : ℤ → V}

theorem submultiplicative (h : 0 < γ) (ht : γ ≤ 1) (n t : ℤ) :
    weight γ n * weight γ t ≤ weight γ (n+t) := by
  rw [weight,weight,← pow_add]
  exact pow_le_pow_of_le_one h.le ht (Int.natAbs_add_le n t)

def move (γ r : ℝ) (t : ℤ) (Y : ℤ → E) (n : ℤ) :=
  (weight γ t / r) • Y (t+n)

theorem move_norm (h : 0 < γ) {r : ℝ} (hr : 0 < r) (t n : ℤ) :
    ‖move γ r t Y n‖ = weight γ t * ‖Y (t+n)‖ / r := by
  rw [move,norm_smul_of_nonneg (div_nonneg (weight_pos h _).le hr.le),div_mul_eq_mul_div]

theorem move_bound (h : 0 < γ) (ht : γ ≤ 1)
    {r : ℝ} (hr : 0 < r) (t : ℤ) (hy : Rated γ Y R) :
    Rated γ (move γ r t Y) (R/r) := by
  intro n
  rw [move_norm h hr,← mul_div_assoc,mul_left_comm,← mul_assoc]
  exact div_le_div_of_nonneg_right
    ((mul_le_mul_of_nonneg_right (submultiplicative h ht t n) (norm_nonneg _)).trans
      (hy (t+n))) hr.le

omit [NormedSpace ℝ E] in
theorem peak (hy : Rated γ Y R) (hn : ¬ Rated γ Y B) (hb : 0 ≤ B) :
    ∃ r > B, Rated γ Y r ∧ ∃ t, r/2 ≤ weight γ t * ‖Y t‖ := by
  let v := fun n => weight γ n * ‖Y n‖
  have hv : BddAbove (Set.range v) := ⟨R,by rintro _ ⟨n,rfl⟩; exact hy n⟩
  let r := sSup (Set.range v)
  have hx (n : ℤ) : weight γ n * ‖Y n‖ ≤ r := le_csSup hv (Set.mem_range_self n)
  have h : B < r := lt_of_not_ge fun h => hn (fun n => (hx n).trans h)
  refine ⟨r,h,hx,?_⟩
  by_contra! hh
  have hl : r ≤ r/2 := csSup_le (Set.range_nonempty _) (by
    rintro _ ⟨n,rfl⟩
    exact (hh n).le)
  linarith only [hb,h,hl]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Laurent
end
