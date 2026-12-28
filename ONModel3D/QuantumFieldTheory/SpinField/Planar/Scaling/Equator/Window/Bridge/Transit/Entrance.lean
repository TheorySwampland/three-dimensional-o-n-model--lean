module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Transit.Protect

/-! Insert entrance to a spatial set into a bare word. On the full
initial table this is precisely entrance recorded in the final table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Transit

open MeasureTheory
open NonGaussian.Threshold (betaChi_pos)
open NonGaussian.Bridge NonGaussian.Bridge.Chain
open scoped ENNReal

variable {Λ : Finset Site} (a b : ↥Λ)
local notation "G" => freeGraph betaChi_pos.le Λ

def entrance (A : Finset Site) : Kernel ↥Λ :=
  fun w => Thermal.Length.Arrival.mark (fun x : ↥Λ => x.val ∈ A) w * bare G a b w

theorem entrance_act (A : Finset Site) (q : ↥Λ → ℝ) :
    act (entrance a b A) (Z G) q =
      Z G q * Thermal.Length.Arrival.visit G q a b (fun x => x.val ∈ A) := by
  unfold Thermal.Length.Arrival.visit tested
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun w => ?_
  rw [entrance,mul_assoc,bare_vacuum,mul_left_comm]

theorem entrance_test (A : Finset Site) {F : Reading ↥Λ} (hm : Measurable F) :
    let T := {r : ↥Λ → ℝ | ∃ i ∈ Mesh.visited r, i.val ∈ A}
    act (entrance a b A) (Z G * F) 1 =
      act (bare G a b) (Z G * T.indicator F) 1 := by
  intro T
  refine tsum_congr fun w => ?_
  rw [entrance,mul_comm _ (bare G a b w),mul_assoc,
    ← integrate_smul _ ((measurable_Z G).mul hm)]
  refine congrArg (_ * ·) (Mesh.integrate_support w 1 fun r _ hr => ?_)
  have ht : r ∈ T ↔ ∃ i ∈ w, i.val ∈ A := by
    change (∃ i ∈ Mesh.visited r, i.val ∈ A) ↔ _
    simp only [Mesh.mem_visited]
    exact exists_congr fun i => and_congr (hr i) Iff.rfl
  simp only [Pi.mul_apply,Thermal.Length.Arrival.mark]
  by_cases h : r ∈ T
  · rw [ite_eq_left (ht.mp h),one_mul,Set.indicator_of_mem h]
  rw [ite_eq_right (mt ht.mpr h),zero_mul,Set.indicator_of_notMem h,mul_zero]

theorem entrance_law (A : Finset Site) {F : Reading ↥Λ} (hm : Measurable F)
    {W : History ↥Λ → ℝ} (hw : ∀ h, 0 ≤ W h)
    (he : ∀ h : History ↥Λ, 0 ≤ h 0 → h 0 ≤ 1 → F (h 0) = ENNReal.ofReal (W h))
    (hi : Integrable W (Occupation.law G a b)) :
    act (entrance a b A) (Z G * F) 1 = Z G 1 *
      ENNReal.ofReal (∫ h in touches A, W h ∂Occupation.law G a b) := by
  let T := {r : ↥Λ → ℝ | ∃ i ∈ Mesh.visited r, i.val ∈ A}
  have ht : MeasurableSet T := Mesh.measurable_visited {s : Finset ↥Λ | ∃ i ∈ s, i.val ∈ A}
  rw [entrance_test _ _ _ hm,bare_act _ (hm.indicator ht),Marked.law_total _ _ _ _ (hm.indicator ht),
    ofReal_integral_eq_lintegral_ofReal hi.integrableOn (.of_forall hw)]
  have he' : (fun h : History ↥Λ => T.indicator F (h 0)) =
      (touches A).indicator (fun h => F (h 0)) := rfl
  rw [he',lintegral_indicator (measurable_touches _)]
  refine congrArg (_ * ·) (lintegral_congr_ae ?_)
  filter_upwards [ae_restrict_of_ae (Marked.law_bound G a b (q := 1) zero_le_one)] with h hh
  exact he h hh.1 hh.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Transit
end
