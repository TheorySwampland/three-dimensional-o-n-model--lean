module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge.Projection.Barrier
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Transit.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Marks.Price

/-! Word kernels on the finite graph with the actual coupling. The event of an
entrance and the two time penalties still have their original definitions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge.Projection

open MeasureTheory Finset
open NonGaussian.Bridge NonGaussian.Bridge.Chain
open NonGaussian.Relative (clock)
open Equator.Window.Bridge
open Equator.Window.Bridge.Transit
open scoped ENNReal

abbrev localGraph (β : Length.Band) (Λ : Finset Site) :=
  freeGraph (Length.in_band β.property).1.le Λ

variable {Λ : Finset Site} (β : Length.Band) (a b : ↥Λ)

def entrance (A : Finset Site) : Kernel ↥Λ :=
  fun w => Thermal.Length.Arrival.mark (fun x : ↥Λ => x.val ∈ A) w * bare (localGraph β Λ) a b w

theorem entrance_act (A : Finset Site) (q : ↥Λ → ℝ) :
    act (entrance β a b A) (Z (localGraph β Λ)) q =
      Z (localGraph β Λ) q * Thermal.Length.Arrival.visit (localGraph β Λ) q a b (fun x => x.val ∈ A) := by
  unfold Thermal.Length.Arrival.visit tested
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun w => ?_
  rw [entrance,mul_assoc,bare_vacuum,mul_left_comm]

theorem entrance_test (A : Finset Site) {F : Reading ↥Λ} (hm : Measurable F) :
    let T := {r : ↥Λ → ℝ | ∃ i ∈ Mesh.visited r, i.val ∈ A}
    act (entrance β a b A) (Z (localGraph β Λ) * F) 1 =
      act (bare (localGraph β Λ) a b) (Z (localGraph β Λ) * T.indicator F) 1 := by
  intro T
  refine tsum_congr fun w => ?_
  rw [entrance,mul_comm _ (bare (localGraph β Λ) a b w),mul_assoc,
    ← integrate_smul _ ((measurable_Z (localGraph β Λ)).mul hm)]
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
    (hi : Integrable W (Occupation.law (localGraph β Λ) a b)) :
    act (entrance β a b A) (Z (localGraph β Λ) * F) 1 = Z (localGraph β Λ) 1 *
      ENNReal.ofReal (∫ h in touches A, W h ∂Occupation.law (localGraph β Λ) a b) := by
  let T := {r : ↥Λ → ℝ | ∃ i ∈ Mesh.visited r, i.val ∈ A}
  have ht : MeasurableSet T := Mesh.measurable_visited {s : Finset ↥Λ | ∃ i ∈ s, i.val ∈ A}
  rw [entrance_test _ _ _ _ hm,bare_act _ (hm.indicator ht),Marked.law_total _ _ _ _ (hm.indicator ht),
    ofReal_integral_eq_lintegral_ofReal hi.integrableOn (.of_forall hw)]
  have he' : (fun h : History ↥Λ => T.indicator F (h 0)) =
      (touches A).indicator (fun h => F (h 0)) := rfl
  rw [he',lintegral_indicator (measurable_touches _)]
  refine congrArg (_ * ·) (lintegral_congr_ae ?_)
  filter_upwards [ae_restrict_of_ae (Marked.law_bound (localGraph β Λ) a b (q := 1) zero_le_one)] with h hh
  exact he h hh.1 hh.2


def payment (f : Site → ↥Λ) (A : Finset Site) : Kernel ↥Λ :=
  fun w => ∑ x ∈ A, Marks.atSite (f x) (bare (localGraph β Λ) a b) w

theorem payment_act {q : ↥Λ → ℝ} (f : Site → ↥Λ) (A : Finset Site)
    (hq : ∀ x ∈ A, q (f x) = 1) {F : Reading ↥Λ} (hm : Measurable F) :
    act (payment β a b f A) F q =
      act (bare (localGraph β Λ) a b) (fun r => ∑ x ∈ A, spend (f x) 1 F r) q := by
  rw [Marks.act_sum _ _ (f := fun x => spend (f x) 1 F)
    (fun _ _ => measurable_spend _ _ hm)]
  unfold act payment
  simp only [sum_mul]
  rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  refine sum_congr rfl fun x hx => ?_
  change act (Marks.atSite (f x) (bare (localGraph β Λ) a b)) F q =
    act (bare (localGraph β Λ) a b) (spend (f x) 1 F) q
  rw [Marks.atSite_eq _ _ hm,timed,hq x hx]

theorem payment_law {q : ↥Λ → ℝ} (hn : 0 ≤ q) (hu : q ≤ 1)
    (f : Site → ↥Λ) (A : Finset Site) (hq : ∀ x ∈ A, q (f x) = 1)
    {F : Reading ↥Λ} (hm : Measurable F)
    {W : History ↥Λ → ℝ} (hw : ∀ h, 0 ≤ W h)
    (he : ∀ h : History ↥Λ, 0 ≤ h 0 → h 0 ≤ 1 → F (h 0) = ENNReal.ofReal (W h))
    (hi : Integrable (fun h => (clock f).spent A h * W h) (Marked.law (localGraph β Λ) q a b)) :
    act (payment β a b f A) (Z (localGraph β Λ) * F) q = Z (localGraph β Λ) q *
      ENNReal.ofReal (∫ h, (clock f).spent A h * W h ∂Marked.law (localGraph β Λ) q a b) := by
  let R : Reading ↥Λ := fun r => ∑ x ∈ A, spend (f x) 1 F r
  have hr : Measurable R := measurable_fun_sum _ fun _ _ => measurable_spend _ _ hm
  have hp : (fun r => ∑ x ∈ A, spend (f x) 1 (Z (localGraph β Λ) * F) r) = Z (localGraph β Λ) * R := by
    funext r
    simp only [Pi.mul_apply,R,spend,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm ..
  rw [payment_act _ _ _ _ _ hq ((measurable_Z _).mul hm),hp,bare_act _ hr,
    Marked.law_total _ _ _ _ hr,ofReal_integral_eq_lintegral_ofReal hi
      (.of_forall fun h => mul_nonneg ((clock f).nonneg _ _) (hw h))]
  refine congrArg (_ * ·) (lintegral_congr_ae ?_)
  filter_upwards [Marked.law_bound (localGraph β Λ) a b hn] with h hh
  have hh' := hh.2.trans hu
  rw [ENNReal.ofReal_mul ((clock f).nonneg _ _),NonGaussian.Relative.Clock.spent,
    ENNReal.ofReal_sum_of_nonneg (fun i _ => ((clock f).bound i h).1),sum_mul]
  refine sum_congr rfl fun x _ => ?_
  change spend (f x) 1 F (h 0) = ENNReal.ofReal (Occupation.time (f x) h) * _
  rw [spend,he h hh.1 hh',Occupation.time_eq hh.1 hh']


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge.Projection
end
