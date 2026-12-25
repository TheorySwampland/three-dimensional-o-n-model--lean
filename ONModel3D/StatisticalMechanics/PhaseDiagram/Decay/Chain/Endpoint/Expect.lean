module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Endpoint.Wide

/-! Averages over the stair of marks. Bounded functions which tend to zero at almost every
configuration have vanishing averages, and one mark may be moved by a small amount which
depends on the other marks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F G : ℕ → Ω → ℝ} {S : Set Ω} {M : ℝ}

theorem bounded_integrable {f : Ω → ℝ} (hf : Measurable f) (hS : ∀ᵐ w ∂P, w ∈ S)
    (h : ∀ w ∈ S, |f w| ≤ M) : Integrable f P :=
  .of_bound hf.aestronglyMeasurable M (hS.mono fun w hw => h w hw)

theorem expect_small (hS : ∀ᵐ w ∂P, w ∈ S) (hF : ∀ R, Measurable (F R))
    (hM : ∀ᶠ R in atTop, ∀ w ∈ S, |F R w| ≤ M)
    (h0 : ∀ w ∈ S, Tendsto (fun R => F R w) atTop (𝓝 0)) :
    Tendsto (fun R => ∫ w, F R w ∂P) atTop (𝓝 0) := by
  have h1 := tendsto_integral_filter_of_dominated_convergence (μ := P) (F := F) (f := fun _ => 0)
    (l := atTop) (fun _ => M) (.of_forall fun R => (hF R).aestronglyMeasurable)
    (hM.mono fun R hR => hS.mono fun w hw => hR w hw) (integrable_const M)
    (hS.mono fun w hw => h0 w hw)
  simpa using h1

/-- An inequality at almost every configuration passes to the averages. -/
theorem expect_le (hS : ∀ᵐ w ∂P, w ∈ S) (hF : ∀ R, Measurable (F R)) (hG : ∀ R, Measurable (G R))
    {M' : ℝ} (hM : ∀ᶠ R in atTop, ∀ w ∈ S, |F R w| ≤ M) (hM' : ∀ᶠ R in atTop, ∀ w ∈ S, |G R w| ≤ M')
    (h0 : ∀ w ∈ S, ∀ η : ℝ, 0 < η → ∀ᶠ R in atTop, F R w ≤ G R w + η) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ R in atTop, ∫ w, F R w ∂P ≤ ∫ w, G R w ∂P + η := by
  have h1 := expect_small (P := P) (F := fun R w => max (F R w - G R w) 0) (S := S) (M := M + M') hS
    (fun R => ((hF R).sub (hG R)).max measurable_const) (by
      filter_upwards [hM,hM'] with R h1 h2 w hw
      rw [abs_of_nonneg (le_max_right _ _)]
      refine max_le ((le_abs_self _).trans ((abs_sub _ _).trans (add_le_add (h1 w hw) (h2 w hw)))) ?_
      exact add_nonneg ((abs_nonneg _).trans (h1 w hw)) ((abs_nonneg _).trans (h2 w hw)))
    (fun w hw => by
      rw [Metric.tendsto_nhds]
      intro η hη
      filter_upwards [h0 w hw (η / 2) (half_pos hη)] with R hR
      rw [Real.dist_eq,sub_zero,abs_of_nonneg (le_max_right _ _)]
      exact (max_le (by linarith) (half_pos hη).le).trans_lt (half_lt_self hη))
  filter_upwards [hM,hM',h1.eventually_le_const hη] with R h2 h3 h4
  have i1 := bounded_integrable (hF R) hS h2
  have i2 := bounded_integrable (hG R) hS h3
  have h5 : ∫ w, (F R w - G R w) ∂P ≤ ∫ w, max (F R w - G R w) 0 ∂P :=
    integral_mono (i1.sub i2) ((i1.sub i2).sup (integrable_const 0)) fun w => le_max_left _ _
  rw [integral_sub i1 i2] at h5
  linarith

/-- The value cut at the height `C`. -/
def clip (C t : ℝ) : ℝ := max (-C) (min C t)

theorem clip_abs {C : ℝ} (hC : 0 ≤ C) (t : ℝ) : |clip C t| ≤ C := by
  rw [clip,abs_le]
  exact ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩

theorem clip_eq {C t : ℝ} (h : |t| ≤ C) : clip C t = t := by
  obtain ⟨h1,h2⟩ := abs_le.mp h
  rw [clip,min_eq_right h2,max_eq_right h1]

theorem clip_sub (C s t : ℝ) : |clip C s - clip C t| ≤ |s - t| := by
  unfold clip
  refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
  rw [sub_self,abs_zero,max_eq_right (abs_nonneg _)]
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  rw [sub_self,abs_zero,max_eq_right (abs_nonneg _)]

theorem measurable_clip (C : ℝ) : Measurable (clip C) := by
  unfold clip
  fun_prop

/-- One of two independent variables moves by an amount which depends on the other one. -/
theorem move_first {c : Space} {s ρ : ℝ} {K : ℝ} (hK : ∀ (c d : Space) (s M : ℝ) (F : Space → ℝ),
      0 < s → Measurable F → (∀ y, |F y| ≤ M) →
        |∫ y, F (y + d) ∂dust c s - ∫ y, F y ∂dust c s| ≤ K * M * (‖d‖ / s)) (hK0 : 0 ≤ K)
    (hs : 0 < s) {f : Space × Ω → ℝ} (hf : Measurable f) (hM : ∀ w, |f w| ≤ M) {d : Ω → Space}
    (hd : Measurable d) (hρ : ∀ᵐ w ∂P, ‖d w‖ ≤ ρ) :
    |∫ w, f (w.1 + d w.2,w.2) ∂(dust c s).prod P - ∫ w, f w ∂(dust c s).prod P| ≤ K * M * (ρ / s) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM (0,(P.nonempty_of_neZero).some))
  have hm : Measurable fun w : Space × Ω => (w.1 + d w.2,w.2) := by fun_prop
  have i1 : Integrable (fun w : Space × Ω => f (w.1 + d w.2,w.2)) ((dust c s).prod P) :=
    .of_bound (hf.comp hm).aestronglyMeasurable M (.of_forall fun w => hM _)
  have i2 : Integrable f ((dust c s).prod P) :=
    .of_bound hf.aestronglyMeasurable M (.of_forall fun w => hM _)
  rw [integral_prod_symm _ i1,integral_prod_symm _ i2,← integral_sub i1.integral_prod_right
    i2.integral_prod_right]
  have h1 := norm_integral_le_of_norm_le_const (μ := P) (C := K * M * (ρ / s))
    (f := fun w => (∫ y, f (y + d w,w) ∂dust c s) - ∫ y, f (y,w) ∂dust c s) (hρ.mono fun w hw => by
      refine (hK c (d w) s M (fun y => f (y,w)) hs (hf.comp (by fun_prop)) fun y => hM _).trans ?_
      gcongr)
  simpa using h1

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
