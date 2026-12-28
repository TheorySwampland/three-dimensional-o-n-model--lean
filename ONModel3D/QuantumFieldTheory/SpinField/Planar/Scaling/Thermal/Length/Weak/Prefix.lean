module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Arrival.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Deletion.Word

/-! The finite-field prefix comparison. A cut is made before
the first stay at the entrance vertex. Any radii supported on
the untouched side can then be lowered, including the ghost radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open MeasureTheory NonGaussian NonGaussian.Bridge
open scoped ENNReal

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (g : Graph I E)
    {q : I → ℝ}

omit [Fintype I] in
private theorem run_before {a : I} {h k : History I} {w : List I} (he : k 0 = q * h 0)
    (hw : ∀ i ∈ (a :: w).dropLast, q i = 1) (hh : 0 ≤ h 0) (hh' : h 0 ≤ 1)
    {f f' : History I → ℝ≥0∞}
    (hl : ∀ v u : History I, u 0 = q * v 0 → 0 ≤ v 0 → v 0 ≤ 1 → f v ≤ f' u) :
    run g a w f h ≤ run g a w f' k := by
  induction w generalizing a h k with
  | nil => exact hl _ _ he hh hh'
  | cons j w ih =>
    change ∀ i ∈ a :: (j :: w).dropLast, q i = 1 at hw
    rw [run_cons,run_cons]
    refine mul_le_mul_right (Prediction.hold_pair he (hw _ List.mem_cons_self) hh hh' ?_) _
    intro u v huv hu hu'
    exact ih huv (List.forall_mem_cons.mp hw).2 hu hu'

theorem arrival_delete (hq : 0 ≤ q) (hQ : q ≤ 1) (a j : I) {u : List I}
    (hu : ∀ i ∈ u, q i = 1) {F : (I → ℝ) → ℝ≥0∞} (hf : Measurable F) :
    arrival g 1 a j u (fun h => F (q * h 0)) ≤ arrival g q a j u (fun h => F (h 0)) := by
  have hm : Measurable (fun h : History I => ENNReal.ofReal (vacuum g (h 0))) :=
    ((continuous_vacuum g).measurable.comp (measurable_pi_apply 0)).ennreal_ofReal
  have h₀ : Measurable (fun h : History I => F (h 0) * ENNReal.ofReal (vacuum g (h 0))) :=
    (hf.comp (measurable_pi_apply 0)).mul hm
  have h₁ : Measurable (fun h : History I => F (q * h 0) * ENNReal.ofReal (vacuum g (h 0))) :=
    (hf.comp (measurable_const.mul (measurable_pi_apply 0))).mul hm
  unfold arrival
  split
  · rename_i he
    rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ← run_const_mul g _ _ _ h₁,
      ← run_const_mul g _ _ _ h₀]
    have hs : a :: (u ++ [j]).tail = u ++ [j] := by
      cases u with
      | nil => simp at he; simp [he]
      | cons _ _ => simp at he; simp [he]
    refine run_before g (q := q) (mul_one q).symm ?_ zero_le_one le_rfl ?_
    · rw [hs, List.dropLast_append_of_ne_nil (by simp : [j] ≠ [])]
      simpa using hu
    · intro v w h hv hv'
      rw [h, mul_left_comm, mul_left_comm _ (F _)]
      exact mul_le_mul_right (Prediction.vacuum_fraction g hq hQ hv hv') _
  · exact le_rfl

variable {A B : I → Prop} {a b : I}

/-- Compare a visit in the original graph to first-entrance readings
after a deletion. The continuation bound is needed only at possible entrances. -/
theorem visit_delete (hq : 0 ≤ q) (hQ : q ≤ 1) (ha : ¬ A a) (hs : ∀ i, B i → A i)
    (ht : ∀ i, ¬ A i → q i = 1) {c : ℝ≥0∞} {H : I → (I → ℝ) → ℝ≥0∞}
    (hm : ∀ j, Measurable (H j))
    (he : ∀ j r, Entered g 1 A j r → c * Arrival.visit g r j b B ≤ H j (q * r)) :
    c * Arrival.visit g 1 a b B ≤ Arrival.enter g q a A H := by
  refine (Arrival.compare g zero_le_one ha hs (F := fun j r => H j (q * r)) he).trans ?_
  refine tsum_le_tsum fun p => arrival_delete g hq hQ _ _ ?_ (hm _)
  exact fun i hi => ht i (p.property.2.1 i hi)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak
