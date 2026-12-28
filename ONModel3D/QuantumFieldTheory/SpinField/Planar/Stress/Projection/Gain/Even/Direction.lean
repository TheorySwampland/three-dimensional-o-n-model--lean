module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Even.Edge
public import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Graph
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Character comparison at a clamped block

A real character supported off the block has its largest conditional
mean at aligned spins. Subtract that maximum before pairing with a
centered block reading. The result is a coefficientwise domination by
the change in density under clamping.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Even

open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist Filter MeasureTheory
open scoped Topology

variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E]
    {S T : Finset I} {x y : E → I} {J : E → ℝ}
    {F G W : (I → Circle) → ℝ} {β M : ℝ}

def pinnedWeight (S : Finset I) (W : (I → Circle) → ℝ) (z : I → Circle) :=
  W (fixAngles S 1 z)

def centeredWeight (F W : (I → Circle) → ℝ) (z : I → Circle) :=
  (F z - Twist.average W F) * W z

omit [Fintype I] in
theorem continuous_pinnedWeight (S : Finset I) (hW : Continuous W) :
    Continuous (pinnedWeight S W) :=
  hW.comp ((continuous_fixAngles S).comp (continuous_const.prodMk continuous_id))

omit [DecidableEq I] in
theorem continuous_centeredWeight (hF : Continuous F) (hW : Continuous W) :
    Continuous (centeredWeight F W) :=
  (hF.sub continuous_const).mul hW

omit [Fintype I] in
theorem character_fix (hd : Disjoint S T) {p : XY.Charge I} (hp : DependsOn p (T : Set I))
    (a z : I → Circle) : p (fixAngles S a z) = p z :=
  hp fun _ hi => ite_eq_right (Finset.disjoint_left.mp hd.symm hi)

private theorem conditional_eq (q : E → XY.Charge I) (J : E → ℝ)
    (hd : Disjoint S T) {p : XY.Charge I} (hp : DependsOn p (T : Set I)) (a : I → Circle) :
    conditional S (XY.angleWeight q J 1) (fun z => XY.re (p z)) a =
      XY.angleAverage (fun e => cut S (q e)) J (phases S q a) (XY.realTest p 1) := by
  rw [conditional, pinned_eq_partition, XY.angleAverage, pinned]
  have he (z) : XY.angleWeight q J 1 (fixAngles S a z) =
      XY.angleWeight (fun e => cut S (q e)) J (phases S q a) z := by
    unfold XY.angleWeight
    refine congrArg Real.exp (Finset.sum_congr rfl fun i _ => ?_)
    rw [Pi.one_apply, mul_one, charge_fixAngles]
    rfl
  simp only [character_fix hd hp, he, XY.realTest, ContinuousMap.coe_mk, mul_one]

theorem conditional_le (hJ : 0 ≤ J) (hd : Disjoint S T)
    {p : XY.Charge I} (hp : DependsOn p (T : Set I)) (a : I → Circle) :
    conditional S (graphWeight x y J) (fun z => XY.re (p z)) a ≤
      conditional S (graphWeight x y J) (fun z => XY.re (p z)) 1 := by
  rw [graphWeight_eq, conditional_eq _ _ hd hp, conditional_eq _ _ hd hp, phases_one]
  exact XY.comparison _ hJ (fun _ => le_rfl) _ _ _

omit [DecidableEq I] in
theorem average_bound (hW : Continuous W) (hw : ∀ z, 0 < W z) (hF : Continuous F)
    (hm : ∀ z, |F z| ≤ M) : |Twist.average W F| ≤ M := by
  have hZ := total_pos hW hw
  rw [Twist.average, abs_div, abs_of_pos hZ, div_le_iff₀ hZ, ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans ?_
  refine integral_mono ((hF.mul hW).abs.integrable_of_hasCompactSupport (.of_compactSpace _))
    ((hW.const_mul _).integrable_of_hasCompactSupport (.of_compactSpace _)) ?_
  intro z
  dsimp only
  rw [abs_mul, abs_of_pos (hw z)]
  exact mul_le_mul_of_nonneg_right (hm z) (hw z).le

omit [DecidableEq I] in
theorem centeredWeight_zero (hW : Continuous W) (hw : ∀ z, 0 < W z) (hF : Continuous F) :
    (∫ z, centeredWeight F W z ∂XY.product I) = 0 := by
  simp only [centeredWeight, sub_mul]
  erw [integral_sub ((hF.mul hW).integrable_of_hasCompactSupport (.of_compactSpace _))
    ((hW.const_mul _).integrable_of_hasCompactSupport (.of_compactSpace _)), integral_const_mul,
    Twist.average, div_mul_cancel₀ _ (total_pos hW hw).ne', sub_self]

private theorem pin_gap (hW : Continuous W) (hw : ∀ z, 0 < W z) (hG : Continuous G)
    {c : ℝ} (a : I → Circle) (h : conditional S W G a ≤ c) :
    pinned S (fun z => (G z - c) * W z) a ≤ 0 := by
  rw [conditional, div_le_iff₀ (pinned_pos S hW hw a)] at h
  unfold pinned at h ⊢
  simp only [sub_mul]
  have hc := (continuous_fixAngles S).comp (continuous_const.prodMk continuous_id :
    Continuous (fun z : I → Circle => (a, z)))
  erw [integral_sub (((hG.fun_mul hW).comp hc).integrable_of_hasCompactSupport (.of_compactSpace _))
    (((hW.const_mul _).comp hc).integrable_of_hasCompactSupport (.of_compactSpace _)),
    integral_const_mul]
  exact sub_nonpos.mpr h

private theorem centered_gap (hW : Continuous W) (hw : ∀ z, 0 < W z) (hF : Continuous F)
    (hf : DependsOn F (S : Set I)) (hm : ∀ z, |F z| ≤ M) (hG : Continuous G)
    {c : ℝ} (h : ∀ a, conditional S W G a ≤ c) :
    |∫ z, centeredWeight F W z * G z ∂XY.product I| ≤
      2*M*(c * (∫ z, W z ∂XY.product I) - ∫ z, G z * W z ∂XY.product I) := by
  let X := fun z => F z - Twist.average W F
  let Y := fun z => (G z - c) * W z
  have hX : Continuous X := hF.sub continuous_const
  have hY : Continuous Y := (hG.sub continuous_const).mul hW
  have h₀ := continuous_centeredWeight hF hW
  have he : (∫ z, centeredWeight F W z * G z ∂XY.product I) =
      ∫ z, X z * pinned S Y z ∂XY.product I := by
    rw [integral_pinned S hY hX (fun _ _ he => congrArg (· - _) (hf he))]
    have he' (z) : X z * Y z = centeredWeight F W z * G z - c * centeredWeight F W z := by
      unfold X Y centeredWeight
      ring
    simp only [he']
    erw [integral_sub ((h₀.fun_mul hG).integrable_of_hasCompactSupport (.of_compactSpace _))
      ((h₀.const_mul _).integrable_of_hasCompactSupport (.of_compactSpace _)), integral_const_mul,
      centeredWeight_zero hW hw hF, mul_zero, sub_zero]
  rw [he]
  have hZ := continuous_pinned S hY
  refine abs_integral_le_integral_abs.trans (le_trans
    (b := ∫ a, 2*M * (-pinned S Y a) ∂XY.product I) ?_ ?_)
  · refine integral_mono ((hX.mul hZ).abs.integrable_of_hasCompactSupport (.of_compactSpace _))
      ((hZ.neg.const_mul _).integrable_of_hasCompactSupport (.of_compactSpace _)) ?_
    intro z
    have hv : pinned S Y z ≤ 0 := pin_gap hW hw hG z (h z)
    have hu : |X z| ≤ 2*M := by
      rw [two_mul]
      exact (abs_sub _ _).trans (add_le_add (hm z) (average_bound hW hw hF hm))
    dsimp only
    rw [abs_mul, abs_of_nonpos hv]
    exact mul_le_mul_of_nonneg_right hu (neg_nonneg.mpr hv)
  · rw [integral_const_mul, integral_neg, integral_pinned_one S hY]
    simp only [Y, sub_mul]
    erw [integral_sub ((hG.fun_mul hW).integrable_of_hasCompactSupport (.of_compactSpace _))
      ((hW.const_mul _).integrable_of_hasCompactSupport (.of_compactSpace _)),
      integral_const_mul, neg_sub]

theorem centered_pin_le (hJ : 0 ≤ J) (hF : Continuous F) (hf : DependsOn F (S : Set I))
    (hm : ∀ z, |F z| ≤ M) (hd : Disjoint S T)
    {p : XY.Charge I} (hp : DependsOn p (T : Set I)) :
    let W := graphWeight x y J
    let m := marginal S W 1
    m * |∫ z, centeredWeight F W z * XY.re (p z) ∂XY.product I| ≤
      2*M*((∫ z, pinnedWeight S W z * XY.re (p z) ∂XY.product I) -
           m * ∫ z, W z * XY.re (p z) ∂XY.product I) := by
  intro W m
  let G := fun z => XY.re (p z)
  have hw : ∀ z, 0 < W z := graphWeight_pos _ _ _
  have hc : Continuous W := continuous_graphWeight _ _ _
  have hg : Continuous G := XY.continuous_re.comp (map_continuous p)
  have he := centered_gap hc hw hF hf hm hg (conditional_le (x := x) (y := y) hJ hd hp)
  refine (mul_le_mul_of_nonneg_left he (marginal_pos S hc hw 1).le).trans_eq ?_
  have hpin : (∫ z, pinnedWeight S W z * XY.re (p z) ∂XY.product I) =
      pinned S (fun z => G z * W z) 1 := by
    simp only [pinnedWeight, pinned, G, character_fix hd hp]
    exact integral_congr_ae (.of_forall fun _ => mul_comm _ _)
  rw [hpin, mul_left_comm (marginal S W 1), mul_sub]
  refine congrArg (fun t => 2*M*t) (congrArg₂ (· - ·) ?_ ?_)
  · rw [marginal, conditional]
    have hZ := (total_pos hc hw).ne'
    have hP := (pinned_pos S hc hw 1).ne'
    change _ * (pinned S (fun z => G z * W z) 1 / pinned S W 1 * _) = _
    field_simp
  · exact congrArg (m * ·) (integral_congr_ae (.of_forall fun _ => mul_comm _ _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Even
end
