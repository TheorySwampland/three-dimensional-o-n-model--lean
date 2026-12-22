module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arrival.Integral

/-! Summing every suffix rebuilds the two-point response on the
remaining graph. The same arrival operator applies to all terminal
vertices, including the arrival vertex itself. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge

open MeasureTheory
open scoped ENNReal

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (g : Graph I E)
    {q : I → ℝ} {hit good : I → Prop}

theorem arrival_total (hq : 0 ≤ q) (a b j : I) (u : List I) :
    (∑' v, ordinary g q a b (u ++ j :: v)) =
      arrival g q a j u (fun t => ENNReal.ofReal (response g (t 0) j b)) := by
  let F := fun (v : List I) (t : History I) => ordinary g (t 0) j b (j :: v)
  have hf (v) : Measurable (F v) :=
    (measurable_ordinary g j b (j :: v)).comp
      (show Measurable (fun t : History I => t 0) from measurable_pi_apply 0)
  have he (t : History I) (ht : 0 ≤ t 0) :
      (∑' v, F v t) = ENNReal.ofReal (response g (t 0) j b) :=
    (ordinary_cons_sum g _ _ _).symm.trans (ordinary_total g ht _ _)
  simp_rw [ordinary_split]
  rw [← arrival_tsum g q a j u hf]
  exact le_antisymm (arrival_mono g hq fun t ht _ _ => (he t ht).le)
    (arrival_mono g hq fun t ht _ _ => (he t ht).ge)

theorem arrival_le (hq : 0 ≤ q) (a b j : I) (u : List I) :
    (∑' v, ordinary g q a b (u ++ j :: v)) ≤
      ENNReal.ofReal (response g q j b) * arrival g q a j u (fun _ => 1) := by
  rw [arrival_total g hq,← arrival_const_mul g _ _ _ _ _ measurable_const]
  apply arrival_mono g hq
  intro t _ ht _
  rw [mul_one]
  exact ENNReal.ofReal_le_ofReal (response_mono g ht _ _)

theorem arrival_weight (hq : 0 ≤ q) (a b : I) (P : List I → ℝ≥0∞)
    (h : ∀ w, P w * ordinary g q a b w ≠ 0 → Height.First hit good w)
    (hp : ∀ (p : Cut hit good) (v : List I), P (p.word v) = P (p.word [])) :
    (∑' w, P w * ordinary g q a b w) =
      ∑' p : Cut hit good, P (p.word []) * arrival g q a p.val.2 p.val.1
        (fun t => ENNReal.ofReal (response g (t 0) p.val.2 b)) := by
  rw [Cut.supported _ h]
  refine tsum_congr fun p => ?_
  simp_rw [hp p,ENNReal.tsum_mul_left,Cut.word,arrival_total g hq]

theorem ordinary_ends (q : I → ℝ) {a b : I} {w : List I}
    (h : ordinary g q a b w ≠ 0) : w.head? = some a ∧ w.getLast? = some b := by
  cases w with
  | nil => exact (h rfl).elim
  | cons i w =>
    have he : i = a ∧ finish i w = b := by
      by_contra hn
      exact h (by rw [ordinary,ite_eq_right hn])
    rw [List.head?_cons,finish_last,he.2,he.1]
    exact ⟨rfl,rfl⟩

theorem ordinary_first (q : I → ℝ) {a b : I} {w : List I}
    (h : ordinary g q a b w ≠ 0) (hb : hit b) : Height.First hit (fun _ => True) w :=
  Height.first_of_forall (List.mem_of_getLast? (ordinary_ends g q h).2) hb (by simp)

theorem first_total (hq : 0 ≤ q) (a b : I) (hb : hit b) :
    ENNReal.ofReal (response g q a b) =
      ∑' p : Cut hit (fun _ => True), arrival g q a p.val.2 p.val.1
        (fun t => ENNReal.ofReal (response g (t 0) p.val.2 b)) := by
  rw [← ordinary_total g hq,Cut.supported _ (fun _ h => ordinary_first g q h hb)]
  exact tsum_congr fun p => arrival_total g hq a b p.val.2 p.val.1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge
end
