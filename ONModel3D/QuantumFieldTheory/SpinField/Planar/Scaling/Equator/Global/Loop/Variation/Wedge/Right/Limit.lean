module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Variation.Wedge.Right.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Force.Definition
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

/-! Exhaust both vertical strips on a fixed subinterval of the
first ray. Only after taking this limit do we send the subinterval
to the entire ray. This uses no uniform integrability of the moving
lower end of a strip. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Variation.Wedge.Right

open Filter MeasureTheory Real Set
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Shoulder.Corner TwoSided
open Arm.Slot.Step.Jump.Flat

def truncated (S : Finset Sweep.Site → ℝ) (r T x : ℝ) :=
  inside S (Force.D T) (Complex.mk 0 (-x)) -
    inside S (Force.D T ∪ Force.Z T r) (Complex.mk 0 (-x))

variable {S : Finset Sweep.Site → ℝ} {M K r T A B : ℝ}

theorem measurable_truncated (S : Finset Sweep.Site → ℝ) (r T : ℝ) :
    Measurable (truncated S r T) := by
  have hm : Measurable (fun x : ℝ => Complex.mk 0 (-x)) :=
    Complex.measurableEquivRealProd.symm.measurable.comp (measurable_const.prodMk measurable_id'.neg)
  exact (measurable_inside S (K := fun _ => Force.D T) (measurable_snd (Force.measurable_D T)) hm).sub
    (measurable_inside S (K := fun _ => Force.D T ∪ Force.Z T r)
      (measurable_snd ((Force.measurable_D T).union (Force.measurable_Z T r))) hm)

theorem bound (hs : StripEntropy S M) (r T x : ℝ) : ‖truncated S r T x‖ ≤ M+M := by
  rw [Real.norm_eq_abs,truncated]
  exact (abs_sub _ _).trans (add_le_add (inside_bound hs.site _ _) (inside_bound hs.site _ _))

theorem tendsto_truncated (hs : StripEntropy S M) (hf : Inner.FlipInvariant S) (r x : ℝ) :
    Tendsto (fun T => truncated S r T x) atTop (𝓝 (loss S r x)) := by
  have hi (T : ℝ) : Force.D T ⊆ sharp (π/2) :=
    fun z hz => (mem_right_angle z).mpr ⟨hz.2.2,hz.1⟩
  have hu (z : ℂ) (hz : z ∈ sharp (π/2)) : ∀ᶠ T : ℝ in atTop, z ∈ Force.D T := by
    rw [mem_right_angle] at hz
    filter_upwards [eventually_gt_atTop (-z.im)] with T hT
    exact ⟨hz.2,by linarith only [hT],hz.1⟩
  have ha := tendsto_inside hs.submod hs.site Force.measurable_D (.of_forall hi) hu
    (Complex.mk 0 (-x))
  have hb : Tendsto (fun T => inside S (Force.D T ∪ Force.Z T r) (Complex.mk 0 (-x)))
      atTop (𝓝 (ray S r x)) := by
    refine tendsto_inside hs.submod hs.site (B := step r) (K := fun T => Force.D T ∪ Force.Z T r)
      (fun T => (Force.measurable_D T).union (Force.measurable_Z T r))
      (.of_forall fun T => union_subset_union (hi T) (show Force.Z T r ⊆ {z : ℂ | r < z.re ∧ 0 < z.im} from fun _ hz => ⟨hz.1,hz.2.1⟩)) ?_ _
    rintro z (hz|hz)
    · exact (hu z hz).mono fun _ h => .inl h
    filter_upwards [eventually_gt_atTop z.im] with T hT
    exact .inr ⟨hz.1,hz.2,hT⟩
  rw [loss, ← Lo_vertical hf]
  exact ha.sub hb

theorem truncated_le (hs : StripEntropy S M) (r : ℝ) (ha : 0 < A) (hT : A ≤ T) :
    (∫ x in (0:ℝ)..A, truncated S r T x) ≤ Force.F S T T r := by
  have ht := ha.trans_le hT
  have hi : IntegrableOn (truncated S r T) (Ioc 0 T) :=
    Integrable.of_bound (measurable_truncated S r T).aestronglyMeasurable (M+M)
      (.of_forall (bound hs r T))
  have hn : ∀ x, 0 ≤ truncated S r T x := fun x => sub_nonneg.mpr
    (inside_antitone hs.submod hs.site (Force.measurable_D T)
      ((Force.measurable_D T).union (Force.measurable_Z T r)) subset_union_left _)
  have h := intervalIntegral.integral_mono_interval le_rfl ha.le hT
    (.of_forall hn) ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mpr hi)
  refine h.trans_eq ?_
  let g (x : ℝ) := inside S (Force.D T) (Complex.mk 0 x) -
    inside S (Force.D T ∪ Force.Z T r) (Complex.mk 0 x)
  have he := intervalIntegral.integral_comp_neg (a := 0) (b := T) g
  rw [neg_zero, intervalIntegral.integral_of_le (neg_nonpos.mpr ht.le),
    setIntegral_congr_set Ioo_ae_eq_Ioc.symm] at he
  exact he

theorem total_bound (hs : StripEntropy S M) (hf : Inner.FlipInvariant S) (he : ExteriorDecay S)
    (hk : 0 ≤ K) (hh : Step.HalfBound S K) (hr : 0 < r)
    (hb : ∀ᶠ T in atTop, Force.F S T T r ≤ B) : total S r ≤ B := by
  have ht := intervalIntegral_tendsto_integral_Ioi 0 (integrable hs hf he hk hh hr)
    (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop)
  apply le_of_tendsto ht
  filter_upwards [eventually_gt_atTop (0:ℝ)] with A hA
  have hi : Tendsto (fun T => ∫ x in Ioc 0 A, truncated S r T x) atTop
      (𝓝 (∫ x in Ioc 0 A, loss S r x)) :=
    tendsto_integral_filter_of_dominated_convergence (fun _ => M+M)
      (.of_forall fun T => (measurable_truncated S r T).aestronglyMeasurable)
      (.of_forall fun T => .of_forall (bound hs r T))
      (integrableOn_const measure_Ioc_lt_top.ne)
      (.of_forall (tendsto_truncated hs hf r))
  rw [id_eq, intervalIntegral.integral_of_le hA.le]
  apply le_of_tendsto hi
  filter_upwards [eventually_ge_atTop A,hb] with T hT hB
  rw [← intervalIntegral.integral_of_le hA.le]
  exact (truncated_le hs r hA hT).trans hB

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Variation.Wedge.Right
end
