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

omit [DecidableEq I] in
theorem vacuum_delete {p r : I → ℝ} (hq : 0 ≤ q) (hQ : q ≤ 1) (hr : 0 ≤ r) (hp : r ≤ p) :
    (ENNReal.ofReal (vacuum g p))⁻¹ * ENNReal.ofReal (vacuum g r) ≤
      (ENNReal.ofReal (vacuum g (q*p)))⁻¹ * ENNReal.ofReal (vacuum g (q*r)) := by
  have hw (s : I → ℝ) (e : E) : g.weaken (q*s) e =
      g.weaken s e * (Real.sqrt (q (g.left e)) * Real.sqrt (q (g.right e))) := by
    simp only [Graph.weaken,Pi.mul_apply,Real.sqrt_mul (hq _)]
    ring
  have h : vacuum g r * vacuum g (q*p) ≤ vacuum g (q*r) * vacuum g p := by
    refine OrderedPhase.Radial.rotor_partition_lattice g.charge (g.weaken_nonneg (q*r))
      (g.weaken_mono (show q*r ≤ r from fun i => mul_le_of_le_one_left (hr i) (hQ i)))
      (g.weaken_mono (show q*r ≤ q*p from mul_le_mul_of_nonneg_left hp hq)) ?_
    intro e
    simp only [Pi.sub_apply,hw]
    rw [← mul_one_sub,← mul_one_sub]
    exact mul_le_mul_of_nonneg_right (g.weaken_mono hp e) (sub_nonneg.mpr
      ((mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr (hQ _))).trans
        (Real.sqrt_le_one.mpr (hQ _))))
  have he := ENNReal.ofReal_le_ofReal
    ((div_le_div_iff₀ (vacuum_pos g p) (vacuum_pos g (q*p))).mpr h)
  rwa [ENNReal.ofReal_div_of_pos (vacuum_pos g p),ENNReal.ofReal_div_of_pos (vacuum_pos g (q*p)),
    ENNReal.div_eq_inv_mul,ENNReal.div_eq_inv_mul] at he

omit [Fintype I] in
private theorem run_before {p : I → ℝ} {a : I} {h k : History I} {w : List I} (he : k 0 = q * h 0)
    (hw : ∀ i ∈ (a :: w).dropLast, q i = 1) (hh : 0 ≤ h 0) (hh' : h 0 ≤ p)
    {f f' : History I → ℝ≥0∞}
    (hl : ∀ v u : History I, u 0 = q * v 0 → 0 ≤ v 0 → v 0 ≤ p → f v ≤ f' u) :
    run g a w f h ≤ run g a w f' k := by
  induction w generalizing a h k with
  | nil => exact hl _ _ he hh hh'
  | cons j w ih =>
    change ∀ i ∈ a :: (j :: w).dropLast, q i = 1 at hw
    rw [run_cons,run_cons]
    have ha := hw a List.mem_cons_self
    have h₀ : k 0 a = h 0 a := by rw [he,Pi.mul_apply,ha,one_mul]
    rw [hold,hold,h₀]
    refine mul_le_mul_right (setLIntegral_mono' measurableSet_Ioo fun t ht =>
      ih ?_ (List.forall_mem_cons.mp hw).2 (record_nonneg hh ht.1.le)
        ((record_le ht.2.le).trans hh')) _
    funext i
    by_cases hi : i = a
    · subst i
      simp only [record_zero,Function.update_self,Pi.mul_apply,ha,one_mul]
    simp only [record_zero,Function.update_of_ne hi,he,Pi.mul_apply]

theorem arrival_delete_from {p : I → ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hQ : q ≤ 1) (a j : I) {u : List I}
    (hu : ∀ i ∈ u, q i = 1) {F : (I → ℝ) → ℝ≥0∞} (hf : Measurable F) :
    arrival g p a j u (fun h => F (q * h 0)) ≤ arrival g (q*p) a j u (fun h => F (h 0)) := by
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
    refine run_before g (q := q) rfl ?_ hp le_rfl ?_
    · rw [hs, List.dropLast_append_of_ne_nil (by simp : [j] ≠ [])]
      simpa using hu
    · intro v w h hv hv'
      rw [h, mul_left_comm, mul_left_comm _ (F _)]
      exact mul_le_mul_right (vacuum_delete g hq hQ hv hv') _
  · exact le_rfl

theorem arrival_delete (hq : 0 ≤ q) (hQ : q ≤ 1) (a j : I) {u : List I}
    (hu : ∀ i ∈ u, q i = 1) {F : (I → ℝ) → ℝ≥0∞} (hf : Measurable F) :
    arrival g 1 a j u (fun h => F (q * h 0)) ≤ arrival g q a j u (fun h => F (h 0)) := by
  simpa only [mul_one] using arrival_delete_from g zero_le_one hq hQ a j hu hf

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
