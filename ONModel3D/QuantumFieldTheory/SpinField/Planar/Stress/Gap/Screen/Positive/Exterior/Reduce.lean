module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Positive.Exterior.Signal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Positive.Exterior.Family
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Positive.Bound

/-! Pass a signed finite-field reading to the interior zero-field prediction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Positive.Exterior

open Construction Construction.WallGate StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge NonGaussian MeasureTheory Filter
open scoped Topology

open NonGaussian.Threshold (betaChi_pos)

variable {D Ω : Finset Site} {C A B : ℝ} {y : Site} {L : ℕ} {X : Observable}
    {a b : Site → ℝ}

private theorem price_outer (o : ↥Ω) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hB : Dose.Z (induced betaChi o D) (a+b) ≤
      B * ∫ z, tilt (induced betaChi o D) a b z ∂XY.product ↥Ω) :
    price (induced betaChi o (outer D y L)) a b ≤ B * price (induced betaChi o D) a b := by
  have h : XY.freeCoupling betaChi (outer D y L) Ω ≤ XY.freeCoupling betaChi D Ω := by
    intro e
    by_cases he : e.val.1 ∈ outer D y L ∧ target e.val ∈ outer D y L
    · rw [XY.freeCoupling, XY.freeCoupling, ite_eq_left he,
        ite_eq_left ⟨(Finset.mem_sdiff.mp he.1).1, (Finset.mem_sdiff.mp he.2).1⟩]
    rw [XY.freeCoupling, ite_eq_right he]
    exact XY.freeCoupling_nonneg betaChi_pos.le _ _ _
  exact price_le (first o) (last o) (XY.freeCoupling_nonneg betaChi_pos.le _ _) h ha hb hB

theorem reduce (o : ↥Ω) (hD : D ⊆ Ω) (hL : 1 ≤ L)
    (hy : move y (box (8*L)) ⊆ D)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hB : Dose.Z (induced betaChi o D) (a+b) ≤
      B * ∫ z, tilt (induced betaChi o D) a b z ∂XY.product ↥Ω)
    (hs : ∀ x ∉ far D y L, a x = 0 ∧ b x = 0)

    (hC : 0 < C) (hA : 0 < A)
    (hc : Cost betaChi (box (4*L)) (box L) (cubeWall (4*L)) C)
    (hd : Cost betaChi (outer D y L) (far D y L) (move y (cubeWall (4*L+1))) A)
    (hX : Continuous X) (hx : DependsOn X (box (L-1) : Set Site)) :
    |Twist.average (tilt (induced betaChi o D) a b) (sample Ω (X ∘ shift y))| ≤
      C * A * B * prediction X L := by
  have hsub : move y (box (L-1)) ⊆ D := (moved_box y (by omega)).trans hy
  have hremote := signal_support Ω hs
  have hsupport := hremote.mono (Finset.coe_subset.mpr (show far D y L ⊆ D from
    Finset.sdiff_subset))
  have hpos : 0 < price (induced betaChi o D) a b := price_pos (first o) (last o) _ _ _
  rw [tilted_integral o hD hsupport (hX.comp (continuous_shift y))
    ((shift_dependsOn hx y).mono (Finset.coe_subset.mpr hsub)), abs_div, abs_of_pos hpos,
    div_le_iff₀ hpos]
  have hg := prediction_bound hC hA hL hy hc hd hX hx (continuous_signal Ω a b) hremote
    (fun σ => (signal_pos _ _ _ σ).le)
  have hr : far D y L ⊆ outer D y L :=
    Finset.sdiff_subset_sdiff (Finset.Subset.refl _) (moved_box y (by omega))
  have he : price (induced betaChi o (outer D y L)) a b =
      ∫ σ, signal Ω a b σ ∂(Report.freeLaw (outer D y L)).toMeasure :=
    price_integral o (Finset.sdiff_subset.trans hD) (hremote.mono (Finset.coe_subset.mpr hr))

  rw [← he] at hg
  have hp : 0 ≤ prediction X L := by
    rw [prediction_wall hX.measurable]
    exact integral_nonneg fun _ => abs_nonneg _
  refine hg.trans ?_
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (price_outer o ha hb hB) hp) (mul_pos hC hA).le) ?_
  exact le_of_eq (by ac_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Positive.Exterior
end
