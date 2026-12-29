module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Window.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Window.Row
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Continuity
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Cylinder
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Flat.SecondDifference
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

/-! Outer tables may be chosen with quadratic second differences under
translations, without changing the accuracy of their rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Window

open Critical MeasureTheory Filter QFTInfra.Foundation
open Equator.Rigid (normalizedLaw)
open Recovery.Strong.Exterior (Cylinder)
open Recovery.Strong.Magnetic (info info_le)
open Recovery.Layer.Match.Sphere (unit)
open Letter.Packet.Field.Radial (System Ambient outward outward_norm)
open Letter.Packet.Field.Plane (remote)
open Letter.Packet.Field.Annulus (move move_add move_zero measurable_move move_preserving)
open Uniqueness.Rank.Radial.Wall.Read (space)
open ContinuousLinearMap (adjoint)
open scoped Topology

variable {V : Set (Point 2)} {Y : Field 2 → ℝ} {d : ℝ}

/-- The second difference is quadratic in the physical displacement. -/
def Bent (Y : Field 2 → ℝ) : Prop :=
  ∃ D : ℝ, 0 ≤ D ∧ ∀ (ω : Field 2) (x : Point 2),
    |Y (move x ω) + Y (move (-x) ω) - 2 * Y ω| ≤ D * ‖x‖^2

private theorem joint {m : MeasurableSpace (Field 2)} (w : Weight d) (hY : Continuous Y)
    (hm : ∀ v : Point 2, ‖v‖ ≤ d → Measurable[m] (Y ∘ move v)) :
    Measurable[MeasurableSpace.prod inferInstance m]
      (fun p : Point 2 × Field 2 => w.f p.1 * Y (move p.1 p.2)) := by
  refine measurable_uncurry_of_continuous_of_measurable (u := fun v ω => w.f v * Y (move v ω))
    (fun ω => w.f.continuous.mul (continuous_orbit hY ω)) fun v => ?_
  by_cases hv : w.f v = 0
  · simp only [hv,zero_mul]
    exact measurable_const
  · exact (hm v (w.small v hv)).const_mul _

theorem average_measurable {m : MeasurableSpace (Field 2)} (w : Weight d) (hY : Continuous Y)
    (hm : ∀ v : Point 2, ‖v‖ ≤ d → Measurable[m] (Y ∘ move v)) :
    Measurable[m] (average w Y) := by
  let _ : MeasurableSpace (Field 2) := m
  have h : StronglyMeasurable (fun ω => ∫ v, w.f v * Y (move v ω)) :=
    StronglyMeasurable.integral_prod_left' (μ := volume) (E := ℝ)
      (f := fun p : Point 2 × Field 2 => w.f p.1 * Y (move p.1 p.2))
      (Measurable.stronglyMeasurable (joint w hY hm))
  exact h.measurable

private theorem weight_integrable (w : Weight d) : Integrable ⇑w.f :=
  w.f.continuous.integrable_of_hasCompactSupport w.compact

private theorem weighted_bound (w : Weight d) {k : Point 2 → ℝ} {C : ℝ} (hb : ∀ v, |k v| ≤ C) :
    |∫ v, w.f v * k v| ≤ C := by
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((weight_integrable w).const_mul C)
    (.of_forall fun v => ?_)).trans_eq ?_
  · rw [norm_mul,Real.norm_of_nonneg (w.nonneg v),mul_comm]
    exact mul_le_mul_of_nonneg_right (hb v) (w.nonneg v)
  · rw [integral_const_mul,w.total,mul_one]

theorem average_bound (w : Weight d) {C : ℝ} (hb : ∀ ω, |Y ω| ≤ C) (ω : Field 2) :
    |average w Y ω| ≤ C := weighted_bound w fun _ => hb _

/-- Averaging the translation parameter contracts the mean square. -/
theorem square_mean {Ξ : Type} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    (w : Weight d) {k : Point 2 → Ξ → ℝ} (hk : Measurable (Function.uncurry k)) {C : ℝ}
    (hb : ∀ v ξ, |k v ξ| ≤ C) :
    (∫ ξ, (∫ v, w.f v * k v ξ)^2 ∂ρ) ≤ ∫ v, w.f v * ∫ ξ, k v ξ^2 ∂ρ := by
  let H (p : Ξ × Point 2) := w.f p.2 * k p.2 p.1^2
  have hk' : Measurable (fun p : Ξ × Point 2 => k p.2 p.1) := hk.comp measurable_swap
  have hH : Measurable H := (w.f.continuous.measurable.comp measurable_snd).mul (hk'.pow_const 2)
  have hq (v ξ) : k v ξ^2 ≤ C^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hb v ξ) 2
  have hi : Integrable H (ρ.prod volume) := by
    refine (((integrable_const (1:ℝ) (μ := ρ)).mul_prod (weight_integrable w)).mul_const (C^2)).mono'
      hH.aestronglyMeasurable (.of_forall fun p => ?_)
    unfold H
    rw [norm_mul,Real.norm_of_nonneg (w.nonneg _),one_mul,Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hq _ _) (w.nonneg _)
  have hl : Integrable (fun ξ => (∫ v, w.f v * k v ξ)^2) ρ := by
    have hm : StronglyMeasurable (fun ξ => ∫ v, w.f v * k v ξ) :=
      StronglyMeasurable.integral_prod_right' (ν := volume)
        (f := fun p : Ξ × Point 2 => w.f p.2 * k p.2 p.1)
        ((w.f.continuous.measurable.comp measurable_snd).mul hk').stronglyMeasurable
    refine Integrable.of_bound (hm.pow 2).aestronglyMeasurable (C^2) (.of_forall fun ξ => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (weighted_bound w fun v => hb v ξ) 2
  refine (integral_mono hl hi.integral_prod_left fun ξ => ?_).trans_eq ?_
  · exact w.square (hk.comp (measurable_id.prodMk measurable_const)) fun v => hb v ξ
  · rw [integral_integral_swap (f := fun ξ v => H (ξ,v)) hi]
    refine integral_congr_ae (.of_forall fun v => ?_)
    change (∫ ξ, w.f v * k v ξ^2 ∂ρ) = _
    exact integral_const_mul _ _

private theorem orbit_measurable (hY : Continuous Y) :
    Measurable (fun p : Point 2 × Field 2 => Y (move p.1 p.2)) :=
  measurable_uncurry_of_continuous_of_measurable (u := fun v ω => Y (move v ω))
    (continuous_orbit hY) fun v => hY.measurable.comp (measurable_move v)

private theorem weighted_integrable (w : Weight d) (hY : Continuous Y) {C : ℝ}
    (hb : ∀ ω, |Y ω| ≤ C) (ω : Field 2) : Integrable (fun v => w.f v * Y (move v ω)) :=
  (weight_integrable w).mul_bdd (c := C) (continuous_orbit hY ω).aestronglyMeasurable
    (.of_forall fun _ => hb _)

theorem average_mem (w : Weight d) (hY : Cylinder V Y)
    (hm : ∀ v : Point 2, ‖v‖ ≤ d → Measurable[info V] (Y ∘ move v)) :
    average w Y ∈ readings V := by
  obtain ⟨C,_,hb⟩ := hY.bounded
  have hc := hY.continuous
  refine ⟨average_measurable w hc hm,⟨C,average_bound w hb⟩,fun Ξ _ ρ _ F G hF hG h => ?_⟩
  let E (n : ℕ) (v : Point 2) := ∫ ξ, (Y (move v (F n ξ)) - Y (move v (G ξ)))^2 ∂ρ
  have hs (v ω η) : |Y (move v ω) - Y (move v η)| ≤ C+C :=
    (abs_sub _ _).trans (add_le_add (hb _) (hb _))
  have hle (n : ℕ) : (∫ ξ, (average w Y (F n ξ) - average w Y (G ξ))^2 ∂ρ) ≤
      ∫ v, w.f v * E n v := by
    have hk : Measurable (Function.uncurry fun (v : Point 2) (ξ : Ξ) =>
        Y (move v (F n ξ)) - Y (move v (G ξ))) :=
      ((orbit_measurable hc).comp (measurable_fst.prodMk ((hF n).comp measurable_snd))).sub
        ((orbit_measurable hc).comp (measurable_fst.prodMk (hG.comp measurable_snd)))
    refine le_trans (le_of_eq ?_) (square_mean w hk fun v ξ => hs v _ _)
    refine integral_congr_ae (.of_forall fun ξ => ?_)
    simp only [average,mul_sub]
    rw [integral_sub (weighted_integrable w hc hb _) (weighted_integrable w hc hb _)]
  refine squeeze_zero (fun n => integral_nonneg fun ξ => sq_nonneg _) hle ?_
  have hE (n v) : 0 ≤ E n v ∧ E n v ≤ (C+C)^2 := by
    refine ⟨integral_nonneg fun ξ => sq_nonneg _,?_⟩
    have hi := norm_integral_le_of_norm_le_const (μ := ρ) (C := (C+C)^2)
      (f := fun ξ => (Y (move v (F n ξ)) - Y (move v (G ξ)))^2) (.of_forall fun ξ => by
        rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hs v _ _) 2)
    rw [probReal_univ,mul_one] at hi
    exact (le_abs_self _).trans hi
  have hlim (v : Point 2) : Tendsto (fun n => w.f v * E n v) atTop (𝓝 0) := by
    have ht := hY.converges (ρ := ρ) (F := fun n => move v ∘ F n) (G := move v ∘ G)
      (fun n => (measurable_move v).comp (hF n)) ((measurable_move v).comp hG)
      fun f => h (SchwartzMap.compSubConstCLM ℝ v f)
    have ht' := ht.const_mul (w.f v)
    rw [mul_zero] at ht'
    exact ht'
  have hmeas (n : ℕ) : AEStronglyMeasurable (fun v => w.f v * E n v) volume := by
    have hk : Measurable (fun p : Point 2 × Ξ =>
        (Y (move p.1 (F n p.2)) - Y (move p.1 (G p.2)))^2) :=
      (((orbit_measurable hc).comp (measurable_fst.prodMk ((hF n).comp measurable_snd))).sub
        ((orbit_measurable hc).comp (measurable_fst.prodMk (hG.comp measurable_snd)))).pow_const 2
    exact (w.f.continuous.stronglyMeasurable.mul
      (StronglyMeasurable.integral_prod_right' (ν := ρ) hk.stronglyMeasurable)).aestronglyMeasurable
  have hd := tendsto_integral_of_dominated_convergence (fun v => w.f v * (C+C)^2) hmeas
    ((weight_integrable w).mul_const _) (fun n => .of_forall fun v => by
      rw [norm_mul,Real.norm_of_nonneg (w.nonneg v),Real.norm_of_nonneg (hE n v).1]
      exact mul_le_mul_of_nonneg_left (hE n v).2 (w.nonneg v)) (.of_forall hlim)
  rwa [integral_zero] at hd

/-- The weight carries the second difference, so no regularity of the
cylinder enters. -/
theorem average_bent (w : Weight d) (hY : Cylinder V Y) : Bent (average w Y) := by
  obtain ⟨C,hC,hb⟩ := hY.bounded
  have hc := hY.continuous
  obtain ⟨χ,hχ,hχ',hd⟩ := OrderedPhase.Flat.exists_second_difference_bound w.f w.compact
  let K := OrderedPhase.Flat.curvature w.f
  have hK : 0 ≤ K := OrderedPhase.Flat.curvature_nonneg w.f
  have hI : 0 ≤ ∫ v, χ v := integral_nonneg hχ'
  have hiχ : Integrable ⇑χ := χ.continuous.integrable_of_hasCompactSupport hχ
  refine ⟨C*(K*∫ v, χ v) + 4*C,by positivity,fun ω x => ?_⟩
  have hshift (y : Point 2) : average w Y (move y ω) = ∫ v, w.f (v-y) * Y (move v ω) := by
    rw [← integral_add_right_eq_self (fun v => w.f (v-y) * Y (move v ω)) y]
    simp only [add_sub_cancel_right,average,move_add]
  rcases le_or_gt ‖x‖ 1 with hx | hx
  · have hi (y : Point 2) : Integrable (fun v => w.f (v-y) * Y (move v ω)) :=
      ((weight_integrable w).comp_sub_right y).mul_bdd (c := C)
        (continuous_orbit hc ω).aestronglyMeasurable (.of_forall fun _ => hb _)
    have h₀ : average w Y ω = ∫ v, w.f v * Y (move v ω) := rfl
    have hsum : average w Y (move x ω) + average w Y (move (-x) ω) - 2 * average w Y ω =
        ∫ v, (w.f (v+x) - 2 * w.f v + w.f (v-x)) * Y (move v ω) := by
      have e₁ := integral_add (hi x) (hi (-x))
      have e₂ := integral_sub ((hi x).add (hi (-x))) ((weighted_integrable w hc hb ω).const_mul 2)
      simp only [Pi.add_apply] at e₂
      rw [hshift,hshift,h₀,← integral_const_mul,← e₁,← e₂]
      refine integral_congr_ae (.of_forall fun v => ?_)
      simp only [sub_neg_eq_add]
      ring
    rw [hsum,← Real.norm_eq_abs]
    have hb' : Integrable (fun v => C * (K * ‖x‖^2 * χ (v+x))) :=
      ((hiχ.comp_add_right x).const_mul _).const_mul _
    refine (norm_integral_le_of_norm_le hb' (.of_forall fun v => ?_)).trans ?_
    · have h := hd x (v+x) hx
      rw [add_sub_cancel_right] at h
      rw [norm_mul,mul_comm]
      exact mul_le_mul (hb _) h (norm_nonneg _) hC.le
    · rw [integral_const_mul,integral_const_mul,integral_add_right_eq_self (fun v => χ v) x]
      have h₁ : 0 ≤ 4*C*‖x‖^2 := by positivity
      nlinarith only [h₁]
  · have ht : |average w Y (move x ω) + average w Y (move (-x) ω) - 2 * average w Y ω| ≤ 4*C := by
      have h₁ := abs_le.mp (average_bound w hb (move x ω))
      have h₂ := abs_le.mp (average_bound w hb (move (-x) ω))
      have h₃ := abs_le.mp (average_bound w hb ω)
      exact abs_le.mpr ⟨by linarith only [h₁.1,h₂.1,h₃.2],by linarith only [h₁.2,h₂.2,h₃.1]⟩
    have hx' : 1 ≤ ‖x‖^2 := one_le_pow₀ hx.le
    refine ht.trans ?_
    have h₁ : 0 ≤ C*(K*∫ v, χ v)*‖x‖^2 := by positivity
    nlinarith only [h₁,mul_le_mul_of_nonneg_left hx' (show 0 ≤ 4*C by positivity)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Window
end
