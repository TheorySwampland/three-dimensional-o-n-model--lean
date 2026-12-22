module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Walk.Sum

/-! Remove the uncompleted paths with the factorial majorant. This
also applies to a terminal reading which depends on the leftover table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Walk

open Filter MeasureTheory
open scoped ENNReal Topology

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (g : Graph I E)

def lift (F : I → (I → ℝ) → ℝ) : Reading I := fun a h => ENNReal.ofReal (F a (h 0))

omit [DecidableEq I] in
theorem lift_measurable {F : I → (I → ℝ) → ℝ} (hf : ∀ i, Continuous (F i)) (a : I) :
    Measurable (lift F a) :=
  ((hf a).measurable.comp (measurable_pi_apply 0)).ennreal_ofReal

theorem step_real {F : I → (I → ℝ) → ℝ} (hf : ∀ i, Continuous (F i))
    (a : I) (h : History I) (hh : 0 ≤ h 0)
    (hn : ∀ i q, 0 ≤ q → q ≤ h 0 → 0 ≤ F i q) : step g (lift F) a h =
      ENNReal.ofReal (∑ j, g.jump a j * ∫ t in (0 : ℝ)..h 0 a, F j (Function.update (h 0) a t)) := by
  have hu (j : I) : 0 ≤ ∫ t in (0 : ℝ)..h 0 a, F j (Function.update (h 0) a t) :=
    intervalIntegral.integral_nonneg (show 0 ≤ h 0 a from hh a) fun t ht =>
      hn j _ (record_nonneg hh ht.1) (record_le ht.2)
  rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => mul_nonneg (g.jump_nonneg a j) (hu j))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ENNReal.ofReal_mul (g.jump_nonneg a j)]
  exact congrArg (_ * ·) (hold_real a (hf j) h hh (hn j))

theorem le_series {T F : Reading I} (ht : ∀ a, Measurable (T a)) {Q : I → ℝ}
    {C : ℝ} (hc : 0 ≤ C)
    (hb : ∀ a h, 0 ≤ h 0 → h 0 ≤ Q → F a h ≤ ENNReal.ofReal C)
    (hs : ∀ a h, 0 ≤ h 0 → h 0 ≤ Q → F a h ≤ T a h + step g F a h)
    (a : I) (h : History I) (hh : 0 ≤ h 0) (hQ : h 0 ≤ Q) :
    F a h ≤ series g T a h := by
  let R (n : ℕ) := lift (fun _ : I => tailBound g C n)
  have hR (n : ℕ) (j : I) (u : History I) (hu : 0 ≤ u 0) :
      step g (R n) j u ≤ R (n+1) j u := by
    unfold R
    rw [step_real g (fun _ => continuous_tailBound g C n) j u hu
      (fun _ _ h₀ _ => tailBound_nonneg g hc n h₀)]
    exact ENNReal.ofReal_le_ofReal (tailBound_step g hc n hu j)
  have hd (n : ℕ) (j : I) (u : History I) (hu : 0 ≤ u 0) (hl : u 0 ≤ Q) :
      F j u ≤ series g T j u + R n j u := by
    induction n generalizing j u with
    | zero =>
      simpa only [R,lift,tailBound_zero] using (hb j u hu hl).trans
        (le_add_self (b := series g T j u))
    | succ n ih =>
      have hi : step g F j u ≤ step g (series g T + R n) j u :=
        step_mono g j u hu fun i v hv hv' => ih i v hv (hv'.trans hl)
      rw [step_add g (measurable_series g ht)] at hi
      rw [unfold_series g ht,add_assoc]
      exact (hs j u hu hl).trans (add_le_add le_rfl
        (hi.trans (add_le_add le_rfl (hR n j u hu))))
  have hz := tendsto_const_nhds (x := series g T a h) |>.add
    (ENNReal.tendsto_ofReal (tendsto_tailBound g C (h 0)))
  rw [ENNReal.ofReal_zero,add_zero] at hz
  exact ge_of_tendsto hz (Eventually.of_forall fun n => hd n a h hh hQ)

theorem series_eq {T : Reading I} (ht : ∀ a, Measurable (T a)) {Q : I → ℝ}
    {F : I → (I → ℝ) → ℝ} (hf : ∀ a, Continuous (F a))
    (hs : ∀ a h, 0 ≤ h 0 → h 0 ≤ Q → lift F a h = T a h + step g (lift F) a h)
    (a : I) (h : History I) (hh : 0 ≤ h 0) (hQ : h 0 ≤ Q) :
    series g T a h = ENNReal.ofReal (F a (h 0)) := by
  have hc : Continuous fun q => ∑ i, |F i q| :=
    continuous_finsetSum _ fun i _ => (hf i).abs
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := 0) (b := Q)).bddAbove_image hc.continuousOn
  have hb (i : I) (u : History I) (hu : 0 ≤ u 0) (hl : u 0 ≤ Q) :
      lift F i u ≤ ENNReal.ofReal (max C 0) :=
    ENNReal.ofReal_le_ofReal ((le_abs_self _).trans
      ((Finset.single_le_sum (f := fun j => |F j (u 0)|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ i)).trans ((hC ⟨u 0,⟨hu,hl⟩,rfl⟩).trans (le_max_left _ _))))
  exact le_antisymm (series_le g ht (F := lift F) (fun i u h₀ hl => (hs i u h₀ hl).ge)
    a h hh hQ) (le_series g ht (le_max_right _ _) hb (fun i u h₀ hl => (hs i u h₀ hl).le)
      a h hh hQ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Walk
end
