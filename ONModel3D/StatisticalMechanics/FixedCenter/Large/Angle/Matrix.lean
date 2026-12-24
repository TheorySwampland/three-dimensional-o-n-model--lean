module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Angle.Inner
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic

/-! The covariance matrix of the predicted inner currents in the reference
state, uniform-phase-diagram/center/predict.md, equations (1) and (3). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Angle

open MeasureTheory PhaseDiagram LeeYang
open scoped Matrix

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {m d : ℕ}

/-- The edges which start in the inner cube. -/
def inner (m d : ℕ) : Finset (Site × Fin 3) := core m d ×ˢ Finset.univ

theorem mem_inner {e : Site × Fin 3} : e ∈ inner m d ↔ e.1 ∈ core m d := by simp [inner]

theorem inner_subset (hd : 1 ≤ d) : inner m d ⊆ touch m := fun e he => by
  rw [mem_inner, mem_core] at he
  refine mem_touch.mpr (Or.inl (mem_interior.mpr fun k => ?_))
  have := he k
  omega

/-- The part of a lattice table on the inner edges of the cube at a site. -/
def innerTable (a : Site × Fin 3 → ℝ) (m d : ℕ) (x : Site) : Site × Fin 3 →₀ ℝ :=
  Finsupp.onFinset (inner m d) (fun e => if e ∈ inner m d then a (x + e.1, e.2) else 0)
    fun e he => by
      by_contra hn
      exact he (ite_eq_right hn)

/-- The same table indexed by the inner edges. -/
def innerVector (a : Site × Fin 3 → ℝ) (m d : ℕ) (x : Site) (e : ↥(inner m d)) : ℝ :=
  a (x + e.val.1, e.val.2)

/-- The table read by the cube at a site. -/
def cubeTable (a : Site × Fin 3 → ℝ) (m : ℕ) (x : Site) (b : ↥(touch m)) : ℝ :=
  a (x + b.val.1, b.val.2)

variable (a : Site × Fin 3 → ℝ) (x : Site)

theorem sum_cut (hd : 1 ≤ d) (w : ↥(touch m) → ℝ → ℝ) (hw : ∀ b, w b 0 = 0) :
    ∑ b, w b (cut m d (cubeTable a m x) b) =
      ∑ e : ↥(inner m d), w ⟨e.val, inner_subset hd e.property⟩ (innerVector a m d x e) := by
  classical
  symm
  refine Fintype.sum_of_injective
    (fun e : ↥(inner m d) => (⟨e.val, inner_subset hd e.property⟩ : ↥(touch m)))
    (fun e f h => Subtype.ext (congrArg (fun q : ↥(touch m) => q.val) h)) _ _ (fun b hb => ?_)
    fun e => ?_
  · have hn : b.val.1 ∉ core m d := fun hc => hb ⟨⟨b.val, mem_inner.mpr hc⟩, rfl⟩
    rw [cut, ite_eq_right hn, hw]
  · have he : e.val.1 ∈ core m d := mem_inner.mp e.property
    rw [cut, ite_eq_left he]
    rfl

theorem sum_innerTable (w : Site × Fin 3 → ℝ → ℝ) (hw : ∀ b, w b 0 = 0) :
    (innerTable a m d x).sum w = ∑ e : ↥(inner m d), w e.val (innerVector a m d x e) := by
  classical
  have hs : (innerTable a m d x).support ⊆ inner m d := Finsupp.support_onFinset_subset
  rw [Finsupp.sum_of_support_subset _ hs _ fun b _ => hw b, ← Finset.sum_coe_sort]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [innerTable, Finsupp.onFinset_apply, ite_eq_left e.property]
  rfl

theorem latticeCurvature_inner (hd : 1 ≤ d) :
    latticeCurvature (N := N) β i j (innerTable a m d x) =
      refer N β m (tension i j β m (cut m d (cubeTable a m x))) -
        refer N β m (fun ω => current i j β m (cut m d (cubeTable a m x)) ω ^ 2) := by
  have h1 (σ : SpinConfiguration N) : latticeCost β i j (innerTable a m d x) σ =
      tension i j β m (cut m d (cubeTable a m x)) fun y => σ y.val := by
    rw [latticeCost, sum_innerTable a x _ fun b => by ring]
    exact (sum_cut a x hd (fun b c => β * c^2 * contact i j (σ (left m b).val)
      (σ (right m b).val)) fun b => by ring).symm
  have h2 (σ : SpinConfiguration N) : latticeFlow β i j (innerTable a m d x) σ =
      current i j β m (cut m d (cubeTable a m x)) fun y => σ y.val := by
    rw [latticeFlow, sum_innerTable a x _ fun b => by ring]
    exact (sum_cut a x hd (fun b c => β * c * wedge i j (σ (left m b).val)
      (σ (right m b).val)) fun b => by ring).symm
  rw [latticeCurvature, refer, refer]
  simp only [h1, h2]

/-- The prediction of the current through an inner edge. -/
def forecast (β : ℝ) (h : i ≠ j) (hd : 1 ≤ d) (e : ↥(inner m d)) :
    (↥(cube m) → Spin N) → ℝ :=
  predict β h m (edgeCurrent i j β m ⟨e.val, inner_subset hd e.property⟩)

theorem continuous_forecast (h : i ≠ j) (hd : 1 ≤ d) (e : ↥(inner m d)) :
    Continuous (forecast (N := N) β h hd e) := continuous_predict h (continuous_edgeCurrent _)

/-- The covariance of the predictions. -/
def prediction (N : ℕ+) {i j : Fin N} (β : ℝ) (h : i ≠ j) (m d : ℕ) (hd : 1 ≤ d) :
    Matrix ↥(inner m d) ↥(inner m d) ℝ := fun e f =>
  refer N β m fun ω => forecast β h hd e ω * forecast β h hd f ω

theorem predict_current (h : i ≠ j) (hd : 1 ≤ d) (v : ↥(inner m d) → ℝ)
    (b : ↥(touch m) → ℝ) (hb : ∀ e : ↥(inner m d), b ⟨e.val, inner_subset hd e.property⟩ = v e)
    (hb0 : ∀ q : ↥(touch m), q.val ∉ inner m d → b q = 0) (ω : ↥(cube m) → Spin N) :
    predict β h m (current i j β m b) ω = ∑ e, v e * forecast β h hd e ω := by
  classical
  have hs (ω : ↥(cube m) → Spin N) : current i j β m b ω =
      ∑ e : ↥(inner m d), v e * edgeCurrent i j β m ⟨e.val, inner_subset hd e.property⟩ ω := by
    symm
    refine Fintype.sum_of_injective
      (fun e : ↥(inner m d) => (⟨e.val, inner_subset hd e.property⟩ : ↥(touch m)))
      (fun e f h => Subtype.ext (congrArg (fun q : ↥(touch m) => q.val) h)) _ _ (fun q hq => ?_)
      fun e => ?_
    · rw [hb0 q fun hc => hq ⟨⟨q.val, hc⟩, rfl⟩, mul_zero, zero_mul]
    · rw [hb, edgeCurrent]
      ring
  rw [predict_eq]
  simp only [hs, forecast, predict_eq]
  rw [integral_finsetSum _ fun e _ => (integrable_cond h (site m) (continuous_energy β m)
    (continuous_edgeCurrent _) ω).const_mul _]
  simp only [integral_const_mul]

theorem prediction_form (h : i ≠ j) (hd : 1 ≤ d) (v : ↥(inner m d) → ℝ) :
    v ⬝ᵥ (prediction N β h m d hd *ᵥ v) =
      refer N β m (fun ω => (∑ e, v e * forecast β h hd e ω) ^ 2) := by
  have cf (e : ↥(inner m d)) := continuous_forecast (N := N) (β := β) (m := m) (d := d) h hd e
  have he : (fun ω : ↥(cube m) → Spin N => (∑ e, v e * forecast β h hd e ω) ^ 2) =
      fun ω => ∑ e, ∑ f, v e * v f * (forecast β h hd e ω * forecast β h hd f ω) := funext fun ω => by
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => by ring
  have c1 (e f : ↥(inner m d)) : Continuous fun ω : ↥(cube m) → Spin N =>
      v e * v f * (forecast β h hd e ω * forecast β h hd f ω) :=
    continuous_const.mul ((cf e).mul (cf f))
  rw [he, refer_sum Finset.univ (F := fun e ω => ∑ f, v e * v f *
    (forecast β h hd e ω * forecast β h hd f ω)) fun e => continuous_finsetSum _ fun f _ => c1 e f]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [refer_sum Finset.univ fun f => c1 e f]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [refer_mul, prediction]
  ring

theorem prediction_posSemidef (h : i ≠ j) (hd : 1 ≤ d) :
    (prediction N β h m d hd).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
  · ext e f
    simp only [Matrix.conjTranspose_apply, star_trivial, prediction, mul_comm]
  · rw [star_trivial, prediction_form]
    exact refer_nonneg fun ω => sq_nonneg _

theorem prediction_le (hβ : 0 < β) (hz : spontaneousMagnetization N β = 0) (hm : 0 < m)
    (h : i ≠ j) (hd : 1 ≤ d) (v : ↥(inner m d) → ℝ) :
    v ⬝ᵥ (prediction N β h m d hd *ᵥ v) ≤ β * (v ⬝ᵥ v) := by
  classical
  let b (q : ↥(touch m)) : ℝ := if hq : q.val ∈ inner m d then v ⟨q.val, hq⟩ else 0
  have h1 (e : ↥(inner m d)) : b ⟨e.val, inner_subset hd e.property⟩ = v e := dite_eq_left e.property
  have h2 (q : ↥(touch m)) (hq : q.val ∉ inner m d) : b q = 0 := dite_eq_right hq
  have hp := predict_current (N := N) (β := β) h hd v b h1 h2
  have hJ := continuous_current (N := N) (i := i) (j := j) β m b
  rw [prediction_form]
  simp only [← hp]
  have hs := refer_spread_eq hβ hz hm h b
  have h0 : 0 ≤ refer N β m (spread β h m b) := refer_nonneg fun ω => spread_nonneg β h m b ω
  have hc := refer_current_sq_le hβ hz hm h b
  have he : ∑ q, β * b q ^ 2 = β * (v ⬝ᵥ v) := by
    rw [dotProduct, Finset.mul_sum]
    symm
    refine Fintype.sum_of_injective
      (fun e : ↥(inner m d) => (⟨e.val, inner_subset hd e.property⟩ : ↥(touch m)))
      (fun e f h => Subtype.ext (congrArg (fun q : ↥(touch m) => q.val) h)) _ _ (fun q hq => ?_)
      fun e => ?_
    · rw [h2 q fun hc => hq ⟨⟨q.val, hc⟩, rfl⟩]
      ring
    · rw [h1]
      ring
  linarith

theorem prediction_trace_le (hβ : 0 < β) (hz : spontaneousMagnetization N β = 0) (hm : 0 < m)
    (h : i ≠ j) (hd : 4 ≤ d) :
    (prediction N β h m d (by omega)).trace ≤ 900 * β^2 * m^2 / d := by
  classical
  let e' (e : ↥(inner m d)) : ↥(touch m) := ⟨e.val, inner_subset (by omega) e.property⟩
  have he : Function.Injective e' := fun e f h =>
    Subtype.ext (congrArg (fun q : ↥(touch m) => q.val) h)
  have ht := refer_predict_sq_le hβ hz hm h hd (Finset.univ.image e') fun b hb => by
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hb
    exact (depth_lt_iff (left_mem _)).mpr (mem_inner.mp e.property)
  refine le_trans (le_of_eq ?_) ht
  rw [refer_sum _ fun b => continuous_power (continuous_predict h (continuous_edgeCurrent b)) 2,
    Finset.sum_image fun e _ f _ h => he h, Matrix.trace]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Matrix.diag_apply, prediction]
  exact congrArg _ (funext fun ω => (sq _).symm)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Angle
end
