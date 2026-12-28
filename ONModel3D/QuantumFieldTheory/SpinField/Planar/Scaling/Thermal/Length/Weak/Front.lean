module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Sum

/-! Read a target only up to the first arrival at the field vertex.
An ordinary bridge can visit that vertex again. The terminal loops
after the first arrival are integrated without inspecting their sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open NonGaussian NonGaussian.Bridge Arrival
open scoped ENNReal Classical

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (G : Bridge.Graph I E)
    {q : I → ℝ} {a b : I} {A : I → Prop}

def priorMark (b : I) (A : I → Prop) (w : List I) : ℝ≥0∞ :=
  if Height.First A (· ≠ b) w then 1 else 0

def reach (q : I → ℝ) (a b : I) (A : I → Prop) : ℝ≥0∞ :=
  tested G q a b (priorMark b A)

theorem reach_le_visit : reach G q a b A ≤ visit G q a b A := by
  refine tsum_le_tsum fun w => mul_le_mul_left ?_ _
  unfold priorMark
  split
  · rename_i h
    rw [mark, ite_eq_left h.hit_mem]
  · exact zero_le

theorem reach_finite (hq : 0 ≤ q) : reach G q a b A ≠ ⊤ :=
  ne_top_of_le_ne_top (visit_finite G hq) (reach_le_visit G)

/-- A first-hit test needs the response from the entrance, with no
holding time at that vertex yet used. -/
theorem reach_cut (hq : 0 ≤ q) (a b : I) (A : I → Prop) :
    reach G q a b A = ∑' p : Cut A (· ≠ b), arrival G q a p.val.2 p.val.1
      (fun t => ENNReal.ofReal (response G (t 0) p.val.2 b)) := by
  have hs (w : List I) (hw : priorMark b A w * ordinary G q a b w ≠ 0) :
      Height.First A (· ≠ b) w := by
    by_contra hn
    exact hw (by rw [priorMark,ite_eq_right hn,zero_mul])
  unfold reach tested
  rw [Cut.supported _ hs]
  refine tsum_congr fun p => ?_
  have he (v) : priorMark b A (p.word v) = 1 := ite_eq_left (p.valid v)
  simp_rw [he,one_mul]
  exact arrival_total G hq a b p.val.2 p.val.1

omit [Fintype I] [DecidableEq I] in
theorem prior_of_prefix {u v : List I} {i : I} (ha : A i)
    (hu : ∀ y ∈ u, y ≠ b) : Height.First A (· ≠ b) (u ++ i :: v) := by
  induction u with
  | nil => exact .inl ha
  | cons j u ih =>
    exact .inr ⟨hu _ List.mem_cons_self,ih (fun y hy => hu y (List.mem_cons_of_mem _ hy))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak
