module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Path.Upper

/-! A factorial error bound for the unfinished part of the
upper approximation on the original continuous walk. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Path

open Filter MeasureTheory
open scoped Topology ENNReal
variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    {g : Bridge.Graph I E} {T F H : I → (I → ℝ) → ℝ} {q : I → ℝ}

theorem next_eq (g : Bridge.Graph I E) (ht : Regular T) (hf : Regular F)
    (i : I) (q : I → ℝ) :
    next g T F i q = (∫ t in (0:ℝ)..q i, T i (Function.update q i t)) +
      ∑ j, g.jump i j * ∫ t in (0:ℝ)..q i, F j (Function.update q i t) := by
  have hh (j : I) : Continuous (fun t => g.jump i j * F j (Function.update q i t)) := continuous_const (y := g.jump i j) |>.mul (along (hf.1 j) i q)
  rw [next]
  unfold rate
  rw [intervalIntegral.integral_add ((along (ht.1 i) i q).intervalIntegrable ..)
    ((continuous_finsetSum _ fun j _ => hh j).intervalIntegrable ..),
    intervalIntegral.integral_finsetSum (fun j _ => (hh j).intervalIntegrable ..)]
  simp only [intervalIntegral.integral_const_mul]

theorem lift_next (g : Bridge.Graph I E) (ht : Regular T) (hf : Regular F)
    (i : I) (h : History I) (h₀ : 0 ≤ h 0) (h₁ : h 0 ≤ 1) :
    Walk.lift (next g T F) i h =
      Walk.last T i h + Walk.step g (Walk.lift F) i h := by
  have hv (H : I → (I → ℝ) → ℝ) (hh : Regular H) (j : I) :
      0 ≤ ∫ t in (0:ℝ)..h 0 i, H j (Function.update (h 0) i t) :=
    intervalIntegral.integral_nonneg (show 0 ≤ h 0 i from h₀ i)
      fun _ hp => hh.2 j _ (inside h₀ h₁ hp).1 (inside h₀ h₁ hp).2
  rw [Walk.step_real g hf.1 i h h₀ (fun j q hq hu => hf.2 j q hq (hu.trans h₁)),
    Walk.lift,next_eq g ht hf,ENNReal.ofReal_add (hv T ht i)
      (Finset.sum_nonneg fun j _ => mul_nonneg (g.jump_nonneg i j) (hv F hf j))]
  exact congrArg (· + _) (hold_real i (ht.1 i) h h₀
    (fun q hq hu => ht.2 i q hq (hu.trans h₁))).symm

omit [DecidableEq I] in
theorem Regular.bound (ht : Regular T) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ i q, 0 ≤ q → q ≤ 1 → T i q ≤ C := by
  have hc : Continuous (fun q => ∑ i, |T i q|) :=
    continuous_finsetSum _ fun _ _ => (ht.1 _).abs
  obtain ⟨K,hK⟩ := (isCompact_Icc (a := 0) (b := (1:I → ℝ))).bddAbove_image hc.continuousOn
  refine ⟨max K 0,le_max_right _ _,fun i q h₀ h₁ => ?_⟩
  refine (le_abs_self _).trans ((Finset.single_le_sum (f := fun j => |T j q|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans ?_)
  exact (hK ⟨q,⟨h₀,h₁⟩,rfl⟩).trans (le_max_left _ _)

theorem unfinished (g : Bridge.Graph I E) (ht : Regular T) {C : ℝ} (hc : 0 ≤ C) :
    ∃ B : ℝ, ∀ (n : ℕ) (i : I) (h : History I), 0 ≤ h 0 → h 0 ≤ 1 →
      Walk.lift (upper g T C n) i h ≤ Walk.integral g T i h +
        ENNReal.ofReal (tailBound g B n (h 0)) := by
  obtain ⟨B,hB,hb⟩ := (cap_regular g hc).bound
  let R (n : ℕ) := Walk.lift (fun _ : I => tailBound g B n)
  have hR (n : ℕ) (j : I) (u : History I) (hu : 0 ≤ u 0) :
      Walk.step g (R n) j u ≤ R (n+1) j u := by
    unfold R
    rw [Walk.step_real g (fun _ => continuous_tailBound g B n) j u hu
      (fun _ _ h₀ _ => tailBound_nonneg g hB n h₀)]
    exact ENNReal.ofReal_le_ofReal (tailBound_step g hB n hu j)
  refine ⟨B,?_⟩
  intro n i h h₀ h₁
  induction n generalizing i h with
  | zero =>
    rw [upper,Walk.lift,tailBound_zero]
    exact (ENNReal.ofReal_le_ofReal (hb _ _ h₀ h₁)).trans le_add_self
  | succ n ih =>
    have hf := Walk.measurable_last ht.1
    have hu : Walk.step g (Walk.lift (upper g T C n)) i h ≤
        Walk.step g (Walk.series g (Walk.last T) + R n) i h :=
      Walk.step_mono g i h h₀ fun j v hx hy => ih j v hx (hy.trans h₁)
    rw [Walk.step_add g (Walk.measurable_series g hf)] at hu
    rw [upper,lift_next g ht (upper_regular _ ht hc _ ) _ _ h₀ h₁,
      Walk.integral,Walk.unfold_series g hf,add_assoc]
    exact add_le_add le_rfl (hu.trans (add_le_add le_rfl (hR n i h h₀)))

theorem compare (ht : Regular T) (i : I) {A : ℝ≥0∞}
    (h : ∀ U D ε, 0 < ε → Upper g T U D ε → A ≤ ENNReal.ofReal (U i 1)) :
    A ≤ Walk.integral g T i (initial 1) := by
  obtain ⟨C,hc,hb⟩ := ht.bound
  obtain ⟨B,hB⟩ := unfinished g ht hc
  have he (n : ℕ) : A ≤ Walk.lift (upper g T C (n+1)) i (initial 1) := by
    have hf : Continuous (fun ε => ENNReal.ofReal (bump g (upper g T C (n+1)) ε i 1)) := by
      exact ENNReal.continuous_ofReal.comp (continuous_const.add (continuous_id.mul continuous_const))
    have hh := hf.continuousWithinAt (s := Set.Ioi 0) (x := (0:ℝ))
    have hx := ge_of_tendsto hh (eventually_mem_nhdsWithin.mono fun ε hε =>
      h _ _ ε hε (bumped g ht hc hb n (le_of_lt hε)))
    simpa only [bump,zero_mul,add_zero] using! hx
  have hf := (tendsto_tailBound g B 1).comp (tendsto_add_atTop_nat 1)
  have hp := tendsto_const_nhds (x := Walk.integral g T i (initial 1)) |>.add
    (ENNReal.tendsto_ofReal hf)
  rw [ENNReal.ofReal_zero,add_zero] at hp
  exact ge_of_tendsto hp (Eventually.of_forall fun n =>
    (he n).trans (hB _ i _ zero_le_one le_rfl))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Path
end
