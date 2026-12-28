module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Dose.Spin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Boundary
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Power
import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Graph

/-!
# Comparison with all the ferromagnetic bonds present
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Dose

open Construction Construction.WallGate StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge NonGaussian MeasureTheory Filter
open scoped Topology

variable {Ω : Finset Site}

open LayerBridge.Twist (graphWeight edgeCharge)
open NonGaussian.Threshold (betaChi_pos)

variable {E : Type} [Fintype E] (u v : E → ↥Ω)
    {L M : E → ℝ} {H G : Site → ℝ}

theorem weight_zero (W : (↥Ω → Circle) → ℝ) : weight W 0 = W := by
  funext z
  simp [weight, Pressure.field]

theorem weight_charge (L : E → ℝ) (H : Site → ℝ) :
    weight (graphWeight u v L) H =
      XY.angleWeight (Sum.elim (edgeCharge u v) XY.evaluation)
        (Sum.elim L (fun i : ↥Ω => H i.val)) 1 := by
  funext z
  simp only [weight, Pressure.field, Pi.mul_apply, graphWeight, XY.angleWeight,
    Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.one_apply, mul_one,
    Twist.edgeCharge_apply, Real.exp_add]
  rfl

theorem m_mono (hL : 0 ≤ L) (hM : L ≤ M) (hH : 0 ≤ H) (hG : H ≤ G) (i : ↥Ω) :
    m (graphWeight u v L) H i ≤ m (graphWeight u v M) G i := by
  have hn : ∀ e, 0 ≤ Sum.elim L (fun k : ↥Ω => H k.val) e :=
    Sum.rec (fun e => hL e) (fun k => hH k.val)
  have hm : ∀ e, Sum.elim L (fun k : ↥Ω => H k.val) e ≤
      Sum.elim M (fun k : ↥Ω => G k.val) e :=
    Sum.rec (fun e => hM e) (fun k => hG k.val)
  have ha := XY.comparison (Sum.elim (edgeCharge u v) XY.evaluation)
    hn hm 1 (XY.evaluation i) 1
  rw [m, m, weight_charge, weight_charge]
  simp only [XY.realTest, ContinuousMap.coe_mk, mul_one] at ha
  exact ha

theorem K_le_pair (hL : 0 ≤ L) (i j : ↥Ω) :
    K (graphWeight u v L) 0 i j ≤
      Twist.average (graphWeight u v L) (fun z => XY.re (z i / z j)) := by
  let W := graphWeight u v L
  let A := fun z : ↥Ω → Circle => XY.re (z i / z j) * W z
  let B := fun z : ↥Ω → Circle => XY.re (z i * z j) * W z
  have ha : 0 ≤ ∫ z, A z ∂XY.product ↥Ω := by
    unfold A W
    rw [Twist.graphWeight_eq]
    exact XY.coefficient_nonneg _ hL (XY.evaluation i / XY.evaluation j)
  have hb : 0 ≤ ∫ z, B z ∂XY.product ↥Ω := by
    unfold B W
    rw [Twist.graphWeight_eq]
    exact XY.coefficient_nonneg _ hL (XY.evaluation i * XY.evaluation j)
  have hw : Continuous W := Twist.continuous_graphWeight ..
  have h₁ : Continuous A :=
    (XY.continuous_re.comp ((continuous_apply i).div' (continuous_apply j))).mul hw
  have h₂ : Continuous B :=
    (XY.continuous_re.comp ((continuous_apply i).mul (continuous_apply j))).mul hw
  have he : (fun z : ↥Ω → Circle => XY.im (z i) * XY.im (z j) * W z) =
      fun z => (A z - B z) / 2 := by
    funext z
    simp only [A, B, XY.real_div, XY.real_mul]
    ring
  have hz : 0 < ∫ z, W z ∂XY.product ↥Ω := by
    simpa only [Z, weight_zero] using Z_pos u v L 0
  rw [K, weight_zero, Twist.average, Twist.average]
  refine div_le_div_of_nonneg_right ?_ hz.le
  rw [he, integral_div, integral_sub
    (h₁.integrable_of_hasCompactSupport (.of_compactSpace _))
    (h₂.integrable_of_hasCompactSupport (.of_compactSpace _))]
  change _ ≤ ∫ z, A z ∂XY.product ↥Ω
  linarith only [ha,hb]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Dose
end
