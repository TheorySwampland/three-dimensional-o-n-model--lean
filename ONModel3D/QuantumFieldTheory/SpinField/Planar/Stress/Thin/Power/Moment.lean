module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Power.Root
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Hole.Pin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Hole.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Tube.Average

/-! # Comparison of the wired angle moment and the transverse response -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin

open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist MeasureTheory Filter NonGaussian
open scoped Topology

variable {Ω S T : Finset Site} {C : ℝ}

theorem wire_profile (hd : Disjoint S T) (hc : Angle.UniformCross Ω S T C) :
    ∃ K : ℝ, K ≤ C ∧ Hole.Profile (relativeMass Ω S T) K ∧ Angle.UniformCross Ω S T K := by
  have hb : 0 ≤ (fun _ : ↥(XY.Current.internalBonds Ω) => betaChi) :=
    fun _ => NonGaussian.Threshold.betaChi_pos.le
  have hu : ∀ t : ℝ, 0 < t → Angle.cross (Angle.start Ω) (Angle.stop Ω)
      (fun _ => betaChi) (Angle.pinField (region Ω S) t) (Angle.pinField (region Ω T) t) ≤ C := by
    intro t ht
    rw [Angle.pinField_region, Angle.pinField_region]
    exact hc t ht
  obtain ⟨K, hK, hp, he⟩ := Hole.pin_profile hb (region_disjoint hd) hu
  refine ⟨K, hK, hp, ?_⟩
  intro t ht
  have hx := he t ht
  rw [Angle.pinField_region, Angle.pinField_region] at hx
  exact hx

theorem relativeMass_pos (Ω S T : Finset Site) :
    0 < ∫ a, relativeMass Ω S T a ∂XY.uniform := by
  have hc := continuous_relativeMass Ω S T
  have hp (a) : 0 < relativeMass Ω S T a :=
    pinned_pos _ (continuous_graphWeight _ _ _) (graphWeight_pos _ _ _) _
  exact integral_pos_of_integrable_nonneg_ne_zero (x := 1) hc
    (hc.integrable_of_hasCompactSupport (.of_compactSpace _))
    (fun z => (hp z).le) (hp 1).ne'

theorem cross_le_wire (hd : Disjoint S T) (hc : Angle.UniformCross Ω S T C)
    (h : wire Ω S T ≤ 1 / 8) : Angle.UniformCross Ω S T (4 * wire Ω S T) := by
  obtain ⟨K, _, hp, he⟩ := wire_profile hd hc
  have hm := (div_le_iff₀ (relativeMass_pos Ω S T)).mp (wire_eq Ω S T).symm.le
  intro t ht
  exact (he t ht).trans (hp.le_of_moment (continuous_relativeMass _ _ _) h hm)

namespace RootAngle

theorem wired_integral {V : Type} [Fintype V] [DecidableEq V] (A B : Finset V)
    {W : (V → Circle) → ℝ} (hW : Continuous W) :
    wiredMass A B W (fun _ => ()) 1 =
      ∫ z, joint A B W 1 (fun _ => z) ∂XY.uniform := by
  let e : (Unit → Circle) →* Circle := ⟨⟨fun a => a (), rfl⟩, fun _ _ => rfl⟩
  have hs : Function.Surjective e := fun a => ⟨fun _ => a, rfl⟩
  have hm : MeasurePreserving e (XY.product Unit) XY.uniform :=
    MonoidHom.measurePreserving (continuous_apply ()) hs (by simp)
  have hc : Continuous (fun z => joint A B W 1 (fun _ => z)) :=
    (continuous_joint _ _ hW _).comp (continuous_pi fun _ => continuous_id)
  rw [← hm.map_eq, integral_map hm.aemeasurable hc.aestronglyMeasurable]
  rfl

theorem max_le_integral (hd : Disjoint S T) (hc : Angle.UniformCross Ω S T C) :
    relativeMass Ω S T 1 ≤ Real.exp (2*C) * ∫ z, relativeMass Ω S T z ∂XY.uniform := by
  let W := graphWeight (Angle.start Ω) (Angle.stop Ω) (fun _ => betaChi)
  let Z := ∫ z, W z ∂XY.product ↥Ω
  have hw : Continuous W := continuous_graphWeight _ _ _
  have hz : 0 < Z := total_pos hw (graphWeight_pos _ _ _)
  have hb := NonGaussian.Threshold.betaChi_pos.le
  have hD := region_disjoint (Ω := Ω) hd
  have he := (hc.pinBound_le hd hb le_rfl).aligned hD (fun _ => hb) (Real.exp_pos _).le
  have hm := Tube.marginal_product_le (x := Angle.start Ω) (y := Angle.stop Ω)
    hD (L := fun _ => betaChi) (fun _ => hb)
  dsimp only [marginal] at hm
  rw [wired_integral _ _ hw, div_mul_div_comm, div_le_div_iff₀ (mul_pos hz hz) hz] at hm
  change joint (region Ω S) (region Ω T) W 1 1 ≤ _
  rw [joint_one]
  rw [← mul_assoc] at hm
  have hu := le_of_mul_le_mul_right hm hz
  apply le_of_mul_le_mul_left _ hz
  refine he.trans ?_
  rw [mul_left_comm Z, mul_comm Z]
  exact mul_le_mul_of_nonneg_left hu (Real.exp_pos _).le

theorem moment_gap {F : Circle → ℝ} {K : ℝ} (hp : Hole.Profile F K) (hc : Continuous F) :
    (∫ z, XY.re z * F z ∂XY.uniform) ≤ F 1 - ∫ z, F z ∂XY.uniform := by
  have hz : (∫ z, XY.re z ∂XY.uniform) = 0 := by
    have h := Hole.opposite_integral XY.re
    simp only [Hole.neg_re, integral_neg] at h
    linarith
  have h₁ := XY.continuous_re.integrable_of_hasCompactSupport (μ := XY.uniform)
    (.of_compactSpace _)
  have h₂ := hc.integrable_of_hasCompactSupport (μ := XY.uniform) (.of_compactSpace _)
  have h₃ := (XY.continuous_re.fun_mul hc).integrable_of_hasCompactSupport (μ := XY.uniform)
    (.of_compactSpace _)
  have h := integral_mono h₃ (((integrable_const (F 1)).sub h₂).add (h₁.mul_const (F 1)))
    (fun z => show XY.re z * F z ≤ F 1 - F z + XY.re z * F 1 from by
      have h₄ := hp.mono (z := 1) (w := z) (Hole.re_interval z).2
      linarith only [mul_nonneg (sub_nonneg.mpr h₄)
        (show 0 ≤ 1 + XY.re z by linarith [(Hole.re_interval z).1])])
  simp only [Pi.add_apply, Pi.sub_apply] at h
  rw [integral_add, integral_sub (integrable_const _) h₂, integral_mul_const, hz,
    zero_mul, add_zero, integral_const, probReal_univ, one_smul] at h
  · exact h
  · exact (integrable_const _).sub h₂
  · exact h₁.mul_const _

end RootAngle

theorem wire_le_exp (hd : Disjoint S T) (hc : Angle.UniformCross Ω S T C) :
    wire Ω S T ≤ Real.exp (2*C) - 1 := by
  obtain ⟨_, _, hp, _⟩ := wire_profile hd hc
  rw [wire_eq, div_le_iff₀ (relativeMass_pos _ _ _), sub_mul, one_mul]
  exact (RootAngle.moment_gap hp (continuous_relativeMass _ _ _)).trans
    (sub_le_sub (RootAngle.max_le_integral hd hc) le_rfl)

theorem wire_le (hd : Disjoint S T) (hc : Angle.UniformCross Ω S T C)
    (hC : C ≤ 1 / 8) : wire Ω S T ≤ 16 * C := by
  obtain ⟨_, hk, hp, _⟩ := wire_profile hd hc
  have h₀ := hp.nonneg.trans hk
  refine (wire_le_exp hd hc).trans (sub_le_iff_le_add.mpr ?_)
  apply le_of_mul_le_mul_left _ (Real.exp_pos (-(2*C)))
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (by positivity))
  nlinarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin
end
