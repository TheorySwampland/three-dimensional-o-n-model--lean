module

public import ONModel3D.StatisticalMechanics.Stiffness.Continuity.Weak
public import ONModel3D.StatisticalMechanics.Stiffness.Continuity.Zone
public import ONModel3D.StatisticalMechanics.Stiffness.Continuity.Trig
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-! One-sided limits of quantities that bound the symbols on an open box. If
the kernels converge, a bound of the limiting symbol passes to them. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Continuity

open Filter MeasureTheory
open scoped Topology

theorem isOpenMap_point : IsOpenMap point := by
  have h1 : IsOpenMap fun k : Momentum => fun i => k i / (2 * Real.pi) := by
    have hp : (2 * Real.pi)⁻¹ ≠ 0 := by positivity
    have h : IsOpenMap fun k : Momentum => (2 * Real.pi)⁻¹ • k := isOpenMap_smul₀ hp
    have he : (fun k : Momentum => fun i => k i / (2 * Real.pi)) =
        fun k => (2 * Real.pi)⁻¹ • k := by
      funext k i
      exact div_eq_inv_mul _ _
    rwa [he]
  have h2 : IsOpenMap fun x : Fin 3 → ℝ => fun i => ((x i : ℝ) : UnitAddCircle) :=
    IsOpenMap.piMap (fun _ => QuotientAddGroup.isOpenMap_coe)
      (.of_forall fun _ => QuotientAddGroup.mk_surjective)
  exact h2.comp h1

theorem ae_coord_ne (i : Fin 3) (a : UnitAddCircle) : ∀ᵐ t ∂haar, t i ≠ a := by
  have hm : MeasurePreserving (fun t : Torus => t i) haar AddCircle.haarAddCircle :=
    measurePreserving_eval (fun _ : Fin 3 => AddCircle.haarAddCircle) i
  have h : ∀ᵐ s ∂(AddCircle.haarAddCircle : Measure UnitAddCircle), s ≠ a := by
    rw [ae_iff]
    simp
  exact hm.quasiMeasurePreserving.ae h

theorem point_toZone (t : Torus) : point (toZone t) = t := by
  funext i
  have hp : 2 * Real.pi ≠ 0 := by positivity
  rw [point,toZone_apply,mul_div_cancel_left₀ _ hp]
  exact AddCircle.coe_equivIoc

/-- Almost every class has a nonzero representative in the open cube. -/
theorem ae_toZone : ∀ᵐ t ∂haar, toZone t ∈ interior zone ∧ toZone t ≠ 0 := by
  have h := ae_all_iff.mpr fun i => ae_coord_ne i ((1/2 : ℝ) : UnitAddCircle)
  filter_upwards [h,ae_coord_ne 0 0] with t ht h0
  constructor
  · rw [interior_zone]
    intro i
    have hm := (AddCircle.equivIoc 1 (-(1/2)) (t i)).2
    have hn : (AddCircle.equivIoc 1 (-(1/2)) (t i)).val ≠ 1/2 := by
      intro he
      refine ht i ?_
      rw [← he]
      exact AddCircle.coe_equivIoc.symm
    have h1 : (AddCircle.equivIoc 1 (-(1/2)) (t i)).val < 1/2 :=
      lt_of_le_of_ne (hm.2.trans_eq (by norm_num)) hn
    rw [toZone_apply]
    constructor <;> nlinarith [Real.pi_pos,hm.1]
  · intro he
    refine h0 ?_
    rw [← point_toZone t,he]
    simp [point]

theorem ae_nonneg_of_symbol {F : Momentum → ℂ}
    (h : ∀ k ∈ interior zone, k ≠ 0 → 0 ≤ (F k).re) : ∀ᵐ t ∂haar, 0 ≤ (F (toZone t)).re := by
  filter_upwards [ae_toZone] with t ht
  exact h _ ht.1 ht.2

variable {ι : Type*} {l : Filter ι} {K : ι → Site → ℝ} {K₀ : Site → ℝ} {F : ι → Momentum → ℂ}
  {F₀ : Momentum → ℂ}

/-- A family of nonnegative symbols whose kernels converge at every site. -/
structure Converges (l : Filter ι) (K : ι → Site → ℝ) (K₀ : Site → ℝ) (F : ι → Momentum → ℂ)
    (F₀ : Momentum → ℂ) : Prop where
  density : ∀ᶠ i in l, Density (K i) (fun t => (F i (toZone t)).re)
  nonneg : ∀ᶠ i in l, ∀ k ∈ interior zone, k ≠ 0 → 0 ≤ (F i k).re
  density_limit : Density K₀ (fun t => (F₀ (toZone t)).re)
  nonneg_limit : ∀ k ∈ interior zone, k ≠ 0 → 0 ≤ (F₀ k).re
  kernel : ∀ x, Tendsto (fun i => K i x) l (𝓝 (K₀ x))

theorem Converges.test (h : Converges l K K₀ F F₀) (f : C(Torus,ℝ)) :
    Tendsto (fun i => ∫ t, f t * (F i (toZone t)).re ∂haar) l
      (𝓝 (∫ t, f t * (F₀ (toZone t)).re ∂haar)) := by
  let g : C(Torus,ℂ) := ⟨fun t => (f t : ℂ),Complex.continuous_ofReal.comp f.continuous⟩
  have ht := tendsto_test (h.density.and (h.nonneg.mono fun i hi => ae_nonneg_of_symbol hi))
    h.density_limit (ae_nonneg_of_symbol h.nonneg_limit) h.kernel g
  have hr := (Complex.continuous_re.tendsto _).comp ht
  have he (G : Torus → ℝ) : (∫ t, g t * (G t : ℂ) ∂haar).re = ∫ t, f t * G t ∂haar := by
    simp only [g,ContinuousMap.coe_mk,← Complex.ofReal_mul]
    rw [integral_complex_ofReal,Complex.ofReal_re]
  simpa only [Function.comp_def,he] using hr

variable {V : Set Momentum}

/-- The mean of a symbol against a weight on an open box obeys the bounds on the box. -/
theorem test_bounds {K : Site → ℝ} {F : Momentum → ℂ}
    (h : Density K (fun t => (F (toZone t)).re)) (hz : V ⊆ interior zone) {f : C(Torus,ℝ)}
    (h0 : ∀ t, 0 ≤ f t) (h1 : ∀ t ∉ point '' V, f t = 0) (hf : ∫ t, f t ∂haar = 1) {B : ℝ} :
    ((∀ k ∈ V, (F k).re ≤ B) → ∫ t, f t * (F (toZone t)).re ∂haar ≤ B) ∧
      ((∀ k ∈ V, B ≤ (F k).re) → B ≤ ∫ t, f t * (F (toZone t)).re ∂haar) := by
  have hi : Integrable (fun t => f t * B) haar :=
    (f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)).mul_const B
  have hd := h.integrable_mul f.continuous
  have hm : ∫ t, f t * B ∂haar = B := by rw [integral_mul_const,hf,one_mul]
  constructor <;> intro hB
  · refine (integral_mono hd hi fun t => ?_).trans_eq hm
    dsimp only
    by_cases ht : t ∈ point '' V
    · obtain ⟨k,hk,rfl⟩ := ht
      rw [toZone_point (hz hk)]
      exact mul_le_mul_of_nonneg_left (hB k hk) (h0 _)
    · rw [h1 t ht,zero_mul,zero_mul]
  · refine hm.symm.trans_le (integral_mono hi hd fun t => ?_)
    dsimp only
    by_cases ht : t ∈ point '' V
    · obtain ⟨k,hk,rfl⟩ := ht
      rw [toZone_point (hz hk)]
      exact mul_le_mul_of_nonneg_left (hB k hk) (h0 _)
    · rw [h1 t ht,zero_mul,zero_mul]

/-- Lower bounds of the symbols on an open box are limited by the limiting symbol. -/
theorem Converges.eventually_lt (h : Converges l K K₀ F F₀) (hV : IsOpen V) (hn : V.Nonempty)
    (hz : V ⊆ interior zone) {B : ℝ} (hB : ∀ k ∈ V, (F₀ k).re ≤ B) {a : ι → ℝ}
    (ha : ∀ᶠ i in l, ∀ k ∈ V, a i ≤ (F i k).re) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, a i < B + ε := by
  obtain ⟨f,h0,h1,hf⟩ := exists_test (isOpenMap_point V hV) (hn.image point)
  have hle := (test_bounds h.density_limit hz h0 h1 hf).1 hB
  filter_upwards [h.density,ha,
    (h.test f).eventually_lt_const (hle.trans_lt (lt_add_of_pos_right B hε))] with i hd hi hl
  exact ((test_bounds hd hz h0 h1 hf).2 hi).trans_lt hl

/-- Upper bounds of the symbols on an open box are limited by the limiting symbol. -/
theorem Converges.eventually_gt (h : Converges l K K₀ F F₀) (hV : IsOpen V) (hn : V.Nonempty)
    (hz : V ⊆ interior zone) {B : ℝ} (hB : ∀ k ∈ V, B ≤ (F₀ k).re) {a : ι → ℝ}
    (ha : ∀ᶠ i in l, ∀ k ∈ V, (F i k).re ≤ a i) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, B - ε < a i := by
  obtain ⟨f,h0,h1,hf⟩ := exists_test (isOpenMap_point V hV) (hn.image point)
  have hle := (test_bounds h.density_limit hz h0 h1 hf).2 hB
  filter_upwards [h.density,ha,(h.test f).eventually_const_lt ((sub_lt_self B hε).trans_le hle)]
    with i hd hi hl
  exact hl.trans_le ((test_bounds hd hz h0 h1 hf).1 hi)

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Continuity
end
