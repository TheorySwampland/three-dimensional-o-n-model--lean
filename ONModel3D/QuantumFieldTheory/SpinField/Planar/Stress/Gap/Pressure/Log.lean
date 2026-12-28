module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Pressure.Comparison
public import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Bounds
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Patch

/-!
# Logarithmic pressure and the covariance estimate

The exponential excess is nonnegative by the aligned maximum.
The four partition functions use the same angle space and free
graph. Null edges therefore have no effect on the logarithm.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Pressure

open Construction Construction.WallGate StatisticalMechanics NonGaussian MeasureTheory Filter
open StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open StatisticalMechanics.LayerBridge.Twist (pinned given marginal)

variable {V : Type} [Fintype V] [DecidableEq V] {S T : Finset V} {W : Reading V}
    {R : ℕ} {w : Site → ℝ} {K k : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)}

def logRatio (W : Reading V) (S T : Finset V) : ℝ :=
  Real.log ((pinned (S ∪ T) W 1 * (∫ z, W z ∂XY.product V)) /
    (pinned S W 1 * pinned T W 1))

theorem Ferro.exp_logRatio (h : Ferro W) (S T : Finset V) :
    Real.exp (logRatio W S T) =
      (pinned (S ∪ T) W 1 * (∫ z, W z ∂XY.product V)) / (pinned S W 1 * pinned T W 1) :=
  Real.exp_log (div_pos
    (mul_pos (Twist.pinned_pos _ h.continuous h.pos _) (Twist.total_pos h.continuous h.pos))
    (mul_pos (Twist.pinned_pos _ h.continuous h.pos _) (Twist.pinned_pos _ h.continuous h.pos _)))

theorem Ferro.aligned_iff (h : Ferro W) :
    Aligned W S T k ↔ Real.exp (logRatio W S T) ≤ k := by
  rw [h.exp_logRatio, div_le_iff₀ (mul_pos (Twist.pinned_pos _ h.continuous h.pos _)
    (Twist.pinned_pos _ h.continuous h.pos _)), ← mul_assoc]
  rfl

theorem Ferro.logRatio_nonneg (h : Ferro W) (hd : Disjoint S T) :
    0 ≤ logRatio W S T := by
  have hm : marginal S W 1 ≤ given S T W 1 1 := by
    refine Twist.marginal_le_of_given hd h.continuous h.pos 1 fun b => ?_
    cases h
    exact Twist.given_max hd _ (by assumption) 1 b
  rw [marginal, given, Twist.joint_one,
    div_le_div_iff₀ (Twist.total_pos h.continuous h.pos)
      (Twist.pinned_pos _ h.continuous h.pos _)] at hm
  exact Real.log_nonneg ((one_le_div (mul_pos (Twist.pinned_pos _ h.continuous h.pos _)
    (Twist.pinned_pos _ h.continuous h.pos _))).mpr hm)

theorem source_eq (w : Site → ℝ) (o p : ↥(volume R)) : source o w = source p w := by
  funext z
  obtain ⟨η,rfl⟩ := (XY.points ↥(volume R)).surjective z
  rw [source, source, Pi.mul_apply, Pi.mul_apply, induced_weight _ o (left_subset _),
    induced_weight _ p (left_subset _)]

theorem volume_nonempty (hr : 0 < R) : Nonempty ↥(volume R) := by
  obtain ⟨x,hx⟩ := Angle.wall_nonempty (by omega : 1 ≤ 128*R)
  exact ⟨⟨x, Finset.mem_sdiff.mpr
    ⟨(Finset.mem_sdiff.mp hx).1, Angle.wall_disjoint_of_lt (by omega : R/8 < 128*R) x hx⟩⟩⟩

def pressure (R : ℕ) (w : Site → ℝ) : ℝ :=
  if h : 0 < R then logRatio (source (Classical.choice (volume_nonempty h)) w)
    (region (volume R) (inner R)) (region (volume R) (seam R)) else 0

theorem pressure_eq (hr : 0 < R) (o : ↥(volume R)) (w : Site → ℝ) :
    pressure R w = logRatio (source o w) (region (volume R) (inner R))
      (region (volume R) (seam R)) := by
  rw [pressure, dite_eq_left hr, source_eq _ _ o]

theorem pressure_nonneg (hw : ∀ x, 0 ≤ w x) (R : ℕ) : 0 ≤ pressure R w := by
  by_cases hr : 0 < R
  · let o := Classical.choice (volume_nonempty hr)
    rw [pressure_eq hr o]
    exact (source_ferro o hw).logRatio_nonneg (region_disjoint (inner_disjoint hr))
  rw [pressure, dite_eq_right hr]

theorem pressure_iff (hr : 0 < R) (hw : ∀ x, 0 ≤ w x) (o : ↥(volume R)) :
    Aligned (source o w) (region (volume R) (inner R)) (region (volume R) (seam R)) k ↔
      Real.exp (pressure R w) ≤ k := by
  rw [pressure_eq hr o, (source_ferro o hw).aligned_iff]

theorem pressure_mixes (ht : Current.BoundedTwist) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℕ, 0 < R → ∀ w : Site → ℝ, Profile ν K R w →
      Mixes R w (C * (Real.exp (pressure R w) - 1)) := by
  obtain ⟨k,hk,hq⟩ := outside_aligned ht
  refine ⟨4*k, by positivity, fun R hR w hw => ?_⟩
  let o := Classical.choice (volume_nonempty hR)
  have he := sub_nonneg.mpr (Real.one_le_exp_iff.mpr (pressure_nonneg hw.1 R))
  exact bounded_estimate o hR hw he ((pressure_iff hR hw.1 o).mpr
    (by rw [add_sub_cancel])) (hq R hR o)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Pressure
end
