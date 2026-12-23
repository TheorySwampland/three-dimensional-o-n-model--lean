module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Mirror.Cross
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Signed.Loss

/-! Replace the magnetic window of an experiment by any other normalised window below a fixed multiple of it. The fourth order input and the time bounds persist, since the deficit of the new window is paid by one chain of the old one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Mirror

open MeasureTheory Filter Set
open scoped ENNReal Topology
open Signed (Trial Sequence)
variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
  {g : Graph I E} {v w : I → ℝ} {C : ℝ}

/-- The part of the variance lost at smaller radii. -/
def deficit (g : Graph I E) (w r : I → ℝ) := variance g w 1 - variance g w r

theorem variance_cont (g : Graph I E) (w : I → ℝ) : Continuous (variance g w) :=
  (continuous_family g w 1).congr fun r => family_one g w r

theorem deficit_cont (g : Graph I E) (w : I → ℝ) : Continuous (deficit g w) :=
  continuous_const.sub (variance_cont g w)

omit [DecidableEq I] in
theorem deficit_le (g : Graph I E) (hv : 0 ≤ v) (h : v ≤ C • w) {r : I → ℝ}
    (hr : r ≤ 1) : 0 ≤ deficit g v r ∧ deficit g v r ≤ C^2 * deficit g w r := by
  have he (u : I → ℝ) : deficit g u r =
      ∑ a, ∑ b, u a * u b * (response g 1 a b - response g r a b) := by
    simp only [deficit,variance,spread,Finset.mul_sum,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hp (a b) : 0 ≤ response g 1 a b - response g r a b := sub_nonneg.mpr (response_mono _ hr a b)
  rw [he,he,Finset.mul_sum]
  refine ⟨Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
    mul_nonneg (mul_nonneg (hv a) (hv b)) (hp a b),Finset.sum_le_sum fun a _ => ?_⟩
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  have hm : v a * v b ≤ (C * w a) * (C * w b) :=
    mul_le_mul (h a) (h b) (hv b) ((hv a).trans (h a))
  exact (mul_le_mul_of_nonneg_right hm (hp a b)).trans_eq (by ring)

theorem deficit_integral (g : Graph I E) (hw : 0 ≤ w) (h1 : variance g w 1 = 1) :
    (∫ r, deficit g w r ∂Marks.ensemble g w 1) = 1 - family g w 2 1 := by
  have hf := Marks.ensemble_finite g hw 1
  have hm := Marks.marginal g hw 1 1
  simp only [family_one] at hm
  unfold deficit
  rw [integral_sub (integrable_const _) (Marks.ensemble_integrable g hw 1 (variance_cont g w)),hm,
    integral_const,Marks.family_real g hw,family_one,h1,smul_eq_mul,mul_one]

theorem second_le (g : Graph I E) (hv : 0 ≤ v) (hw : 0 ≤ w) (hC : 0 ≤ C) (h : v ≤ C • w)
    (h1 : variance g v 1 = 1) (h2 : variance g w 1 = 1) :
    1 - family g v 2 1 ≤ C^4 * (1 - family g w 2 1) := by
  rw [← deficit_integral g hv h1,← deficit_integral g hw h2]
  refine (ensemble_le g hv hw hC h (deficit_cont g v)
    fun r _ hr => (deficit_le g hv h hr).1).trans ?_
  have hi := integral_mono_ae (Marks.ensemble_integrable g hw 1 (deficit_cont g v))
    ((Marks.ensemble_integrable g hw 1 (deficit_cont g w)).const_mul (C^2))
    ((Marks.ensemble_bound g w 1).mono fun r hr => (deficit_le g hv h hr.2).2)
  rw [integral_const_mul] at hi
  exact (mul_le_mul_of_nonneg_left hi (sq_nonneg C)).trans_eq (by ring)

variable {J : Type} [Fintype J] [DecidableEq J]

/-- The same graph and marks with a new normalised magnetic window. -/
def retune (A : Trial J) (v : A.I → ℝ) (hv : 0 ≤ v) (h1 : variance A.graph v 1 = 1) : Trial J :=
  { A with w := v, ordinary := hv, unit := h1 }

theorem sequence_retune {ι : Type} {f : Filter ι} {A : ι → Trial J} (h : Sequence A f)
    (v : ∀ i, (A i).I → ℝ) (hv : ∀ i, 0 ≤ v i) (h1 : ∀ i, variance (A i).graph (v i) 1 = 1)
    (hC : 0 ≤ C) (hb : ∀ i, v i ≤ C • (A i).w) :
    Sequence (fun i => retune (A i) (v i) (hv i) (h1 i)) f := by
  refine ⟨?_,fun m => ?_,h.vacuum⟩
  · have ht : Tendsto (fun i => C^4 * (1 - (A i).power 2)) f (𝓝 0) := by
      simpa only [sub_self,mul_zero] using (h.second.const_sub 1).const_mul (C^4)
    have hz : Tendsto (fun i => 1 - (retune (A i) (v i) (hv i) (h1 i)).power 2) f (𝓝 0) :=
      squeeze_zero (fun i => sub_nonneg.mpr
        ((retune (A i) (v i) (hv i) (h1 i)).power_bound 2).2)
        (fun i => second_le (A i).graph (hv i) (A i).ordinary hC (hb i) (h1 i) (A i).unit) ht
    simpa only [sub_sub_cancel,sub_zero] using hz.const_sub 1
  · obtain ⟨B,hB⟩ := h.time m
    refine ⟨C^2 * B,hB.mono fun i hi => ?_⟩
    refine (ensemble_le (A i).graph (hv i) (A i).ordinary hC (hb i)
      ((Marks.dose_cont (A i).V 1).pow m) fun r _ hr =>
        pow_nonneg (Marks.dose_nonneg (A i).positive hr) m).trans ?_
    exact mul_le_mul_of_nonneg_left hi (sq_nonneg C)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Mirror
end
