module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Exchange.TableRadius
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Hölder's inequality for partition functions of angles with imaginary shifts.
In the expansion into characters all coefficients are nonnegative, so the
logarithm is convex under geometric means of the couplings,
research/critical-state/work/moderate.md, section 7.1. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Exchange

open MeasureTheory LeeYang PhaseDiagram
open LayerBridge.Capacity (exchange)
open Large.Plane
open scoped ComplexConjugate

variable {I E : Type} [Fintype I] [Fintype E]

/-- Three readings with the inequality of a weighted geometric mean. -/
def meanCone (I : Type) [Fintype I] (θ : ℝ) : AddSubmonoid C(Fin 3 × (I → Circle),ℂ) where
  carrier := {G | (∀ k, (reading (XY.product I) G k).im = 0) ∧ ∀ s : ℝ, 0 < s →
    (reading (XY.product I) G 1).re ≤ θ * s ^ (1-θ) * (reading (XY.product I) G 0).re +
      (1-θ) * s ^ (-θ) * (reading (XY.product I) G 2).re}
  zero_mem' := by simp [reading]
  add_mem' := by
    rintro G H ⟨h1,h2⟩ ⟨k1,k2⟩
    refine ⟨fun k => by rw [reading_add, Complex.add_im, h1, k1, add_zero], fun s hs => ?_⟩
    simp only [reading_add, Complex.add_re]
    linarith only [h2 s hs, k2 s hs]

theorem isClosed_meanCone (θ : ℝ) :
    IsClosed (meanCone I θ : Set C(Fin 3 × (I → Circle),ℂ)) := by
  have hr (k : Fin 3) := continuous_reading (X := I → Circle) (XY.product I) k
  have h1 : IsClosed {G : C(Fin 3 × (I → Circle),ℂ) |
      ∀ k, (reading (XY.product I) G k).im = 0} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun k => isClosed_eq (Complex.continuous_im.comp (hr k)) continuous_const
  have h2 : IsClosed {G : C(Fin 3 × (I → Circle),ℂ) | ∀ s : ℝ, 0 < s →
      (reading (XY.product I) G 1).re ≤ θ * s ^ (1-θ) * (reading (XY.product I) G 0).re +
        (1-θ) * s ^ (-θ) * (reading (XY.product I) G 2).re} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun s => isClosed_iInter fun _ => isClosed_le
      (Complex.continuous_re.comp (hr 1))
        ((continuous_const.mul (Complex.continuous_re.comp (hr 0))).add
          (continuous_const.mul (Complex.continuous_re.comp (hr 2))))
  exact h1.inter h2

/-- One oriented arrow on an edge, with a separate nonnegative weight for every reading. -/
def arrow (q : E → XY.Charge I) (c : Fin 3 → E × Bool → ℝ) (t : E × Bool) :
    C(Fin 3 × (I → Circle),ℂ) :=
  ⟨fun y => (c y.1 t : ℂ) * (if t.2 then (q t.1 y.2 : ℂ) else conj (q t.1 y.2 : ℂ)), by
    have hb : Continuous (fun y : Fin 3 × (I → Circle) => c y.1 t) :=
      (continuous_of_discreteTopology (f := fun k : Fin 3 => c k t)).comp continuous_fst
    have hq : Continuous (fun y : Fin 3 × (I → Circle) => (q t.1 y.2 : ℂ)) :=
      continuous_subtypeVal.comp ((map_continuous (q t.1)).comp continuous_snd)
    refine (Complex.continuous_ofReal.comp hb).mul ?_
    split
    · exact hq
    · exact Complex.continuous_conj.comp hq⟩

omit [Fintype I] [Fintype E] in
theorem arrow_monomial (q : E → XY.Charge I) {c : Fin 3 → E × Bool → ℝ} {θ : ℝ}
    (hc : ∀ k t, 0 ≤ c k t) (hm : ∀ t, c 1 t ≤ c 0 t ^ θ * c 2 t ^ (1-θ))
    {F : C(Fin 3 × (I → Circle),ℂ)} (hF : F ∈ Submonoid.closure (Set.range (arrow q c))) :
    ∃ (m : Fin 3 → ℝ) (p : XY.Charge I), (∀ k, 0 ≤ m k) ∧ m 1 ≤ m 0 ^ θ * m 2 ^ (1-θ) ∧
      ∀ y, F y = (m y.1 : ℂ) * (p y.2 : ℂ) := by
  induction hF using Submonoid.closure_induction with
  | mem F hF =>
    obtain ⟨⟨e,s⟩,rfl⟩ := hF
    cases s
    · refine ⟨fun k => c k (e,false),(q e)⁻¹,fun k => hc k _,hm _,fun y => ?_⟩
      change _ = (c y.1 (e,false) : ℂ) * (((q e y.2)⁻¹ : Circle) : ℂ)
      rw [Circle.coe_inv_eq_conj]
      rfl
    · exact ⟨fun k => c k (e,true),q e,fun k => hc k _,hm _,fun y => rfl⟩
  | one => exact ⟨1,1,by simp,by simp,fun y => by simp⟩
  | mul F G _ _ hF hG =>
    obtain ⟨m,p,h0,hl,hF⟩ := hF
    obtain ⟨n,r,k0,hn,hG⟩ := hG
    refine ⟨m*n,p*r,fun k => mul_nonneg (h0 k) (k0 k),?_,fun y => ?_⟩
    · simp only [Pi.mul_apply]
      rw [Real.mul_rpow (h0 0) (k0 0), Real.mul_rpow (h0 2) (k0 2)]
      refine (mul_le_mul hl hn (k0 1) (mul_nonneg (Real.rpow_nonneg (h0 0) _)
        (Real.rpow_nonneg (h0 2) _))).trans_eq ?_
      ring
    · rw [ContinuousMap.mul_apply, hF, hG]
      simp only [Pi.mul_apply, Complex.ofReal_mul]
      change _ = _ * ((p y.2 * r y.2 : Circle) : ℂ)
      rw [Circle.coe_mul]
      ring

theorem arrow_mem (q : E → XY.Charge I) {c : Fin 3 → E × Bool → ℝ} {θ : ℝ} (h0 : 0 ≤ θ)
    (h1 : θ ≤ 1) (hc : ∀ k t, 0 ≤ c k t) (hm : ∀ t, c 1 t ≤ c 0 t ^ θ * c 2 t ^ (1-θ)) :
    (⟨fun y : Fin 3 × (I → Circle) => Complex.exp (∑ t : E × Bool,
      ((1 : ℝ) : ℂ) * arrow q c t y), by fun_prop⟩ : C(Fin 3 × (I → Circle),ℂ)) ∈
        meanCone I θ := by
  refine exp_mem (S := Set.range (arrow q c)) (meanCone I θ) (isClosed_meanCone θ) ?_
    Finset.univ (fun _ => 1) (fun _ => zero_le_one) (arrow q c) (fun t => ⟨t,rfl⟩)
  intro F hF r hr
  obtain ⟨m,p,h2,hl,hF⟩ := arrow_monomial q hc hm hF
  obtain ⟨z,hz,hp⟩ := integral_character p
  have hv (k : Fin 3) : reading (XY.product I) ((r:ℂ) • F) k = ((r * z * m k : ℝ) : ℂ) := by
    simp only [reading, ContinuousMap.smul_apply, hF, smul_eq_mul, integral_const_mul, hp]
    push_cast
    ring
  refine ⟨fun k => by rw [hv, Complex.ofReal_im],fun s hs => ?_⟩
  simp only [hv, Complex.ofReal_re]
  have hg := Real.geom_mean_le_arith_mean2_weighted h0 (sub_nonneg.mpr h1)
    (mul_nonneg (Real.rpow_nonneg hs.le (1-θ)) (h2 0))
      (mul_nonneg (Real.rpow_nonneg hs.le (-θ)) (h2 2)) (by ring)
  have he : (s ^ (1-θ) * m 0) ^ θ * (s ^ (-θ) * m 2) ^ (1-θ) = m 0 ^ θ * m 2 ^ (1-θ) := by
    rw [Real.mul_rpow (Real.rpow_nonneg hs.le _) (h2 0),
      Real.mul_rpow (Real.rpow_nonneg hs.le _) (h2 2), ← Real.rpow_mul hs.le,
      ← Real.rpow_mul hs.le]
    have hs1 : s ^ ((1-θ)*θ) * s ^ (-θ*(1-θ)) = 1 := by
      rw [← Real.rpow_add hs, show (1-θ)*θ + -θ*(1-θ) = 0 by ring, Real.rpow_zero]
    linear_combination (m 0 ^ θ * m 2 ^ (1-θ)) * hs1
  rw [he] at hg
  have h := mul_le_mul_of_nonneg_left (hl.trans hg) (mul_nonneg hr hz)
  refine h.trans_eq ?_
  ring

/-- Hölder's inequality for three tables of couplings and shifts. -/
theorem table_holder (q : E → XY.Charge I) {A a : Fin 3 → E → ℝ} (hA : ∀ k e, 0 ≤ A k e)
    {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (hm : ∀ e, A 1 e ≤ A 0 e ^ θ * A 2 e ^ (1-θ))
    (ha : ∀ e, a 1 e = θ * a 0 e + (1-θ) * a 2 e) :
    Real.log (tablePartition q (A 1) (a 1)).re ≤
      θ * Real.log (tablePartition q (A 0) (a 0)).re +
        (1-θ) * Real.log (tablePartition q (A 2) (a 2)).re := by
  let c (k : Fin 3) (t : E × Bool) : ℝ :=
    A k t.1 / 2 * Real.exp (if t.2 then -a k t.1 else a k t.1)
  have hc (k t) : 0 ≤ c k t := mul_nonneg (div_nonneg (hA k _) zero_le_two) (Real.exp_pos _).le
  have hcm (t) : c 1 t ≤ c 0 t ^ θ * c 2 t ^ (1-θ) := by
    obtain ⟨e,b⟩ := t
    have h2 : (2:ℝ)⁻¹ ^ θ * (2:ℝ)⁻¹ ^ (1-θ) = 2⁻¹ := by
      rw [← Real.rpow_add (by norm_num), add_sub_cancel, Real.rpow_one]
    have hx : Real.exp (if b then -a 1 e else a 1 e) =
        Real.exp (if b then -a 0 e else a 0 e) ^ θ *
          Real.exp (if b then -a 2 e else a 2 e) ^ (1-θ) := by
      rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
      refine congrArg _ ?_
      cases b
      · simp only [Bool.false_eq_true, ite_false]
        linear_combination ha e
      · simp only [ite_true]
        linear_combination -(ha e)
    simp only [c, div_eq_mul_inv]
    rw [Real.mul_rpow (mul_nonneg (hA 0 e) (by norm_num)) (Real.exp_pos _).le,
      Real.mul_rpow (mul_nonneg (hA 2 e) (by norm_num)) (Real.exp_pos _).le,
      Real.mul_rpow (hA 0 e) (by norm_num), Real.mul_rpow (hA 2 e) (by norm_num), hx]
    have hq := mul_le_mul_of_nonneg_right (hm e) (mul_nonneg (by norm_num : (0:ℝ) ≤ 2⁻¹)
      (mul_nonneg (Real.rpow_nonneg (Real.exp_pos (if b then -a 0 e else a 0 e)).le θ)
        (Real.rpow_nonneg (Real.exp_pos (if b then -a 2 e else a 2 e)).le (1-θ))))
    refine (le_of_eq (by ring)).trans (hq.trans_eq ?_)
    linear_combination -(A 0 e ^ θ * A 2 e ^ (1-θ) *
      (Real.exp (if b then -a 0 e else a 0 e) ^ θ *
        Real.exp (if b then -a 2 e else a 2 e) ^ (1-θ))) * h2
  have hk := arrow_mem q h0 h1 hc hcm
  have hr (k : Fin 3) : reading (XY.product I)
      (⟨fun y : Fin 3 × (I → Circle) => Complex.exp (∑ t : E × Bool,
        ((1 : ℝ) : ℂ) * arrow q c t y), by fun_prop⟩ : C(Fin 3 × (I → Circle),ℂ)) k =
          tablePartition q (A k) (a k) := by
    rw [reading, tablePartition]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [ContinuousMap.coe_mk, tableWeight, Fintype.sum_prod_type, Fintype.sum_bool, arrow,
      c, shifted_eq]
    refine congrArg _ (Finset.sum_congr rfl fun e _ => ?_)
    simp only [Bool.false_eq_true, ite_true, ite_false]
    push_cast
    ring
  have hp (k : Fin 3) : 0 < (tablePartition q (A k) (a k)).re :=
    (XY.partition_pos q (A k) 1).trans_le (partition_le_table q (hA k) (a k))
  have h := hk.2
  simp only [hr] at h
  set r := (tablePartition q (A 0) (a 0)).re with hr0
  set w := (tablePartition q (A 2) (a 2)).re with hw0
  have h := h (w/r) (div_pos (hp 2) (hp 0))
  have hrp : 0 < r := hp 0
  have hwp : 0 < w := hp 2
  have e1 : (w/r) ^ (1-θ) * r = r ^ θ * w ^ (1-θ) := by
    rw [Real.div_rpow hwp.le hrp.le, Real.rpow_sub hrp, Real.rpow_one]
    field_simp
  have e2 : (w/r) ^ (-θ) * w = r ^ θ * w ^ (1-θ) := by
    rw [Real.rpow_neg (div_pos hwp hrp).le, Real.div_rpow hwp.le hrp.le, Real.rpow_sub hwp,
      Real.rpow_one, inv_div]
    ring
  have hf : (tablePartition q (A 1) (a 1)).re ≤ r ^ θ * w ^ (1-θ) := by
    linear_combination h + θ * e1 + (1-θ) * e2
  refine (Real.log_le_log (hp 1) hf).trans_eq ?_
  rw [Real.log_mul (Real.rpow_pos_of_pos hrp _).ne' (Real.rpow_pos_of_pos hwp _).ne',
    Real.log_rpow hrp, Real.log_rpow hwp]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Exchange
end
