module

public import ONModel3D.StatisticalMechanics.Stiffness.Continuity.Torus
import Mathlib.Topology.UrysohnsLemma

/-! Nonnegative densities whose kernels converge at every site converge when
integrated against continuous functions. Pointwise comparison on an open set
therefore passes to the limit up to an arbitrarily small error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Continuity

open Filter MeasureTheory
open scoped Topology

instance : haar.IsOpenPosMeasure :=
  inferInstanceAs ((Measure.pi fun _ => AddCircle.haarAddCircle).IsOpenPosMeasure)

variable {ι : Type*} {l : Filter ι} {c : ι → Site → ℝ} {c₀ : Site → ℝ} {G : ι → Torus → ℝ}
  {G₀ : Torus → ℝ}

theorem Density.integrable_continuous {c : Site → ℝ} {G : Torus → ℝ} (h : Density c G)
    (f : C(Torus,ℂ)) : Integrable (fun t => f t * (G t : ℂ)) haar :=
  h.integrable.ofReal.bdd_mul f.continuous.aestronglyMeasurable
    (.of_forall fun t => f.norm_coe_le_norm t)

theorem Density.norm_le {c : Site → ℝ} {G : Torus → ℝ} (h : Density c G)
    (h0 : ∀ᵐ t ∂haar, 0 ≤ G t) (f : C(Torus,ℂ)) :
    ‖∫ t, f t * (G t : ℂ) ∂haar‖ ≤ ‖f‖ * c 0 := by
  rw [← h.integral_eq,← integral_const_mul]
  refine norm_integral_le_of_norm_le (h.integrable.const_mul _) ?_
  filter_upwards [h0] with t ht
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg ht]
  exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm t) ht

theorem tendsto_test (hG : ∀ᶠ i in l, Density (c i) (G i) ∧ ∀ᵐ t ∂haar, 0 ≤ G i t)
    (h₀ : Density c₀ G₀) (h0 : ∀ᵐ t ∂haar, 0 ≤ G₀ t)
    (hc : ∀ x, Tendsto (fun i => c i x) l (𝓝 (c₀ x))) (f : C(Torus,ℂ)) :
    Tendsto (fun i => ∫ t, f t * (G i t : ℂ) ∂haar) l (𝓝 (∫ t, f t * (G₀ t : ℂ) ∂haar)) := by
  have hspan : ∀ g ∈ Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := Fin 3))),
      Tendsto (fun i => ∫ t, g t * (G i t : ℂ) ∂haar) l
        (𝓝 (∫ t, g t * (G₀ t : ℂ) ∂haar)) := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨x,rfl⟩ := hg
      have hx := (Complex.continuous_ofReal.tendsto _).comp (hc x)
      rw [← h₀.value x] at hx
      refine hx.congr' ?_
      filter_upwards [hG] with i hi
      exact (hi.1.value x).symm
    | zero =>
      simp only [ContinuousMap.zero_apply,zero_mul,integral_zero]
      exact tendsto_const_nhds
    | add g g' _ _ h1 h2 =>
      have hs := h1.add h2
      rw [← integral_add (h₀.integrable_continuous g) (h₀.integrable_continuous g')] at hs
      simp only [ContinuousMap.add_apply,add_mul]
      refine hs.congr' ?_
      filter_upwards [hG] with i hi
      exact (integral_add (hi.1.integrable_continuous g) (hi.1.integrable_continuous g')).symm
    | smul a g _ h1 =>
      simp only [ContinuousMap.smul_apply,smul_eq_mul,mul_assoc,integral_const_mul]
      exact h1.const_mul a
  have hd : f ∈ (Submodule.span ℂ
      (Set.range (UnitAddTorus.mFourier (d := Fin 3)))).topologicalClosure := by
    rw [UnitAddTorus.span_mFourier_closure_eq_top]
    trivial
  have hp : 0 ≤ c₀ 0 := by
    rw [← h₀.integral_eq]
    exact integral_nonneg_of_ae h0
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨g,hg,hfg⟩ := Metric.mem_closure_iff.mp hd (ε / (4 * (c₀ 0 + 1))) (by positivity)
  have hs {c : Site → ℝ} {G : Torus → ℝ} (h : Density c G) (h' : ∀ᵐ t ∂haar, 0 ≤ G t)
      (hb : c 0 ≤ c₀ 0 + 1) :
      dist (∫ t, f t * (G t : ℂ) ∂haar) (∫ t, g t * (G t : ℂ) ∂haar) ≤ ε / 4 := by
    rw [dist_eq_norm,← integral_sub (h.integrable_continuous f) (h.integrable_continuous g)]
    have hn := h.norm_le h' (f - g)
    simp only [ContinuousMap.sub_apply,sub_mul] at hn
    refine hn.trans ?_
    rw [← dist_eq_norm]
    calc
      _ ≤ ε / (4 * (c₀ 0 + 1)) * (c₀ 0 + 1) :=
        mul_le_mul hfg.le hb (by
          rw [← h.integral_eq]
          exact integral_nonneg_of_ae h') (by positivity)
      _ = _ := by field_simp
  filter_upwards [hG,(hc 0).eventually_le_const (lt_add_one _),
    Metric.tendsto_nhds.mp (hspan g hg) (ε / 4) (by positivity)] with i hi hb h3
  have h1 := hs hi.1 hi.2 hb
  have h2 := hs h₀ h0 (by linarith)
  rw [dist_comm] at h2
  linarith [dist_triangle4 (∫ t, f t * (G i t : ℂ) ∂haar) (∫ t, g t * (G i t : ℂ) ∂haar)
    (∫ t, g t * (G₀ t : ℂ) ∂haar) (∫ t, f t * (G₀ t : ℂ) ∂haar)]

/-- A normalized continuous weight supported in a nonempty open set. -/
theorem exists_test {U : Set Torus} (hU : IsOpen U) (hn : U.Nonempty) :
    ∃ f : C(Torus,ℝ), (∀ t, 0 ≤ f t) ∧ (∀ t ∉ U, f t = 0) ∧ ∫ t, f t ∂haar = 1 := by
  obtain ⟨u,hu⟩ := hn
  obtain ⟨f,hf0,hf1,hf⟩ := exists_continuous_zero_one_of_isClosed hU.isClosed_compl
    (isClosed_singleton (x := u)) (Set.disjoint_singleton_right.mpr fun h => h hu)
  have hi : Integrable f haar :=
    f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hp : 0 < ∫ t, f t ∂haar := by
    refine integral_pos_of_integrable_nonneg_ne_zero f.continuous hi (fun t => (hf t).1) (x := u) ?_
    rw [hf1 rfl]
    exact one_ne_zero
  refine ⟨(∫ t, f t ∂haar)⁻¹ • f,fun t => ?_,fun t ht => ?_,?_⟩
  · exact mul_nonneg (inv_nonneg.mpr hp.le) (hf t).1
  · change _ * f t = 0
    rw [hf0 ht]
    exact mul_zero _
  · change ∫ t, (∫ t, f t ∂haar)⁻¹ * f t ∂haar = 1
    rw [integral_const_mul,inv_mul_cancel₀ hp.ne']

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Continuity
end
