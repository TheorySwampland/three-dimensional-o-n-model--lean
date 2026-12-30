module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Flux
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Plane
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The flux of a conserved continuous current against a time derivative is controlled by its size on the spatial boundary of the plate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Passage

open Filter Set MeasureTheory UniqueCFT.Geometry.Wedge
open scoped Topology ContDiff InnerProductSpace ComplexConjugate

abbrev Current := Fin 3 → ℝ × ℂ → ℂ

def test (h : Fin 3 → Test) (w : Current) : ℂ :=
  ∫ p, ∑ k, ((h k).toFun p : ℂ) * w k p

def through (q : ℝ) (f : ℝ → ℝ) (w : Current) : ℂ :=
  ∫ p : ℝ × ℂ, (f p.1 * plateAt q p.2) • w 0 p

variable {w : Current} {q δ M : ℝ} {C : Fin 3 → ℝ}

theorem continuous_test (h : Fin 3 → Test) (hw : ∀ k, Continuous (w k)) :
    Integrable fun p => ∑ k, ((h k).toFun p : ℂ) * w k p := by
  refine integrable_finsetSum _ fun k _ => ?_
  simp only [← smul_eq_mul,Complex.coe_smul]
  exact ((h k).smooth.continuous.smul (hw k)).integrable_of_hasCompactSupport
    (h k).compact.smul_right

theorem continuous_through (hq : 0 < q) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (cf : HasCompactSupport f) (hw : ∀ k, Continuous (w k)) :
    Integrable fun p : ℝ × ℂ => (f p.1 * plateAt q p.2) • w 0 p := by
  let h := Test.prod f (plateAt q) hf (plateAt_smooth q) cf (plateAt_compact hq)
  exact (h.smooth.continuous.smul (hw 0)).integrable_of_hasCompactSupport h.compact.smul_right

def Far (C : Fin 3 → ℝ) (q δ : ℝ) (w : Current) : Prop :=
  ∀ k (p : ℝ × ℂ), 4*q ≤ ‖p.2‖ → |p.1| ≤ q/4 → ‖w k p‖ ≤ C k * δ

private def envelope (q : ℝ) (p : ℝ × ℂ) : ℝ :=
  (Metric.closedBall (0:ℝ) (q/4)).indicator (fun _ => (1:ℝ)) p.1 *
    ‖fderiv ℝ (plateAt q) p.2‖

private theorem envelope_integrable (hq : 0 < q) : Integrable (envelope q) := by
  have hi : Integrable ((Metric.closedBall (0:ℝ) (q/4)).indicator (fun _ => (1:ℝ))) :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne)
  have hh : Integrable (fderiv ℝ (plateAt q)) := ((plateAt_smooth q).continuous_fderiv (by simp)).integrable_of_hasCompactSupport
    ((plateAt_compact hq).fderiv (𝕜 := ℝ))
  rw [Measure.volume_eq_prod]
  exact hi.mul_prod hh.norm

private theorem envelope_nonneg (q : ℝ) (p : ℝ × ℂ) : 0 ≤ envelope q p :=
  mul_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _) (norm_nonneg _)

private theorem edge_bound (hq : 0 < q) (hf : Far C q δ w) (hδ : 0 ≤ δ)
    (hC : ∀ k, 0 ≤ C k) {P : ℝ → ℝ} (hM : 0 ≤ M) (hb : ∀ t, |P t| ≤ M)
    (hz : ∀ t, q/4 ≤ |t| → P t = 0) (k : Fin 3) (p : ℝ × ℂ) :
    ‖((P p.1 * fderiv ℝ (plateAt q) p.2 (arrow k).2 : ℝ) : ℂ) * w k p‖ ≤
      M * envelope q p * C k * δ := by
  have hn := mul_nonneg (mul_nonneg (mul_nonneg hM (envelope_nonneg q p)) (hC k)) hδ
  by_cases ht : |p.1| ≤ q/4
  · by_cases hy : 4*q ≤ ‖p.2‖
    · have he : envelope q p = ‖fderiv ℝ (plateAt q) p.2‖ := by
        rw [envelope,indicator_of_mem,one_mul]
        rwa [Metric.mem_closedBall,Real.dist_eq,sub_zero]
      have ha : ‖(arrow k).2‖ ≤ 1 := by fin_cases k <;> simp [arrow]
      have hd : |fderiv ℝ (plateAt q) p.2 (arrow k).2| ≤ envelope q p := by
        rw [he,← Real.norm_eq_abs]
        exact ((fderiv ℝ (plateAt q) p.2).le_opNorm _).trans
          (mul_le_of_le_one_right (norm_nonneg _) ha)
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,mul_assoc (M * envelope q p)]
      exact mul_le_mul (mul_le_mul (hb _) hd (abs_nonneg _) hM) (hf k p hy ht)
        (norm_nonneg _) (mul_nonneg hM (envelope_nonneg q p))
    · have he : plateAt q =ᶠ[𝓝 p.2] fun _ => 1 := by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds (not_le.mp hy)]
          with z hz using plateAt_one hq hz.le
      rw [he.fderiv_eq,fderiv_fun_const,Pi.zero_apply,zero_apply,mul_zero,Complex.ofReal_zero,zero_mul,norm_zero]
      exact hn
  · rw [hz _ (not_le.mp ht).le,zero_mul,Complex.ofReal_zero,zero_mul,norm_zero]
    exact hn

theorem edge (hq : 0 < q) (hC : ∀ k, 0 ≤ C k) (hM : 0 ≤ M) :
    ∃ K ≥ (0:ℝ), ∀ P f : ℝ → ℝ, ContDiff ℝ ∞ P → ContDiff ℝ ∞ f → HasCompactSupport P →
      HasCompactSupport f → (∀ t, HasDerivAt P (f t) t) → (∀ t, |P t| ≤ M) →
      (∀ t, q/4 ≤ |t| → P t = 0) → ∀ w : Current, (∀ k, Continuous (w k)) →
      (∀ φ, test (gradient φ) w = 0) → ∀ δ ≥ 0, Far C q δ w → ‖through q f w‖ ≤ K * δ := by
  let N (p : ℝ × ℂ) := ∑ k, M * envelope q p * C k
  have hi : Integrable N := integrable_finsetSum _ fun k _ =>
    ((envelope_integrable hq).const_mul M).mul_const (C k)
  refine ⟨∫ p, N p,integral_nonneg (fun p => Finset.sum_nonneg fun k _ =>
    mul_nonneg (mul_nonneg hM (envelope_nonneg q p)) (hC k)),?_⟩
  intro P f hP hf cP cf hd hb hz w hw hdiv δ hδ hfar
  let φ := Test.prod P (plateAt q) hP (plateAt_smooth q) cP (plateAt_compact hq)
  rw [← norm_neg,← zero_sub,← hdiv φ,test,through,
    ← integral_sub (continuous_test _ hw) (continuous_through hq hf cf hw),← integral_mul_const]
  refine norm_integral_le_of_norm_le (hi.mul_const δ) (.of_forall fun p => ?_)
  let E (k : Fin 3) := ((P p.1 * fderiv ℝ (plateAt q) p.2 (arrow k).2 : ℝ) : ℂ) * w k p
  have he : (∑ k, ((gradient φ k).toFun p : ℂ) * w k p) -
      (f p.1 * plateAt q p.2) • w 0 p = ∑ k, E k := by
    rw [← Complex.coe_smul,smul_eq_mul]
    simp only [φ,E,gradient_prod hP (plateAt_smooth q) cP (plateAt_compact hq) hd,
      Fin.sum_univ_three,Complex.ofReal_add,Complex.ofReal_mul,arrow]
    simp
    ring
  rw [he]
  unfold N
  rw [Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ =>
    edge_bound hq hfar hδ hC hM hb hz k p)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Passage
