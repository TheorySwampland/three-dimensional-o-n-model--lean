module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Flow.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flow.Physical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A stress reading along the moving slots, with its work against the
blended velocity as time derivative, gives the active insertion rule.
Histories which cannot occur are set to zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Flow

open Thermal.Exclusion.Delete.Exterior
open Thermal.Exclusion.Delete.Exterior.Shell hiding kernel
open Thermal.Exclusion.Delete.Exterior.Shell.Flow (Ready total chart agreement shear strain work stress)
open Packing (sites Admits)
open Stress (Tensor)
open Stress.Fixed (contraction)
open Stress.WardFlux (jac)
open QFTInfra.Foundation QFTInfra.CFT Filter MeasureTheory
open scoped Classical Topology ContDiff

variable {S : Finset (Point 2)} {s : Slots} {x y : Point 2} {ρ t : ℝ}
    {V : Point 2 → Point 2} {G : Slots → ℝ → ℝ} {Q : Point 2 → Tensor}

/-- One more slot reads the entries of `Q` at its present position. -/
structure Slotted (G : Slots → ℝ → ℝ) (s : Slots) (ρ t : ℝ) (Q : Point 2 → Tensor) : Prop where
  tensor : stress Q
  value : ∀ x ∈ region (Point 2), x ∉ sites s → ∀ j : Entry,
    G ((x,j)::s) t = Q (chart ρ t x) j.1 j.2
  continuous : ∀ x ∈ region (Point 2), x ∉ sites s → ContinuousAt Q (chart ρ t x)

/-- The readings for the histories which occur in the expansion. -/
def cut (G : Slots → ℝ → ℝ) (s : Slots) : ℝ → ℝ := if Reached s then G s else fun _ => 0

theorem cut_eq (h : Reached s) (G : Slots → ℝ → ℝ) : cut G s = G s := ite_eq_left h

theorem shear_continuous (hV : ContDiff ℝ ∞ V) (a b : Fin 3) :
    Continuous (fun x => shear V x a b) := by
  have hj (a b : Fin 3) : Continuous (fun x => jac V x a b) :=
    ((contDiff_pi.mp hV a).continuous_fderiv (by simp)).clm_apply continuous_const
  have hs (a b : Fin 3) : Continuous (fun x => strain V x a b) :=
    ((hj a b).add (hj b a)).div_const 2
  exact (hs a b).sub (((continuous_finsetSum _ fun i _ => hs i i).div_const 3).mul continuous_const)

theorem kernel_continuous (h : Ready ρ t) (S : Finset (Point 2)) (j : Entry) :
    Continuous (fun y => kernel S ρ t y j) :=
  (ContinuousLinearMap.continuous_det.comp
    (h.close.smooth.continuous_fderiv (by simp))).abs.mul
      ((shear_continuous (rigid_smooth h S) j.1 j.2).comp h.close.smooth.continuous)

theorem kernel_work (S : Finset (Point 2)) (ρ t : ℝ) (Q : Point 2 → Tensor) (y : Point 2) :
    ∑ j : Entry, kernel S ρ t y j * Q (total (t*ρ⁻¹) y) j.1 j.2 =
      |(fderiv ℝ (total (t*ρ⁻¹)) y).det| • work Q (rigid S ρ t) (total (t*ρ⁻¹) y) := by
  rw [work,contraction,smul_eq_mul,Finset.mul_sum,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [kernel]
  ring

theorem change (h : Ready ρ t) (S : Finset (Point 2)) (Q : Point 2 → Tensor) :
    (∫ x, work Q (rigid S ρ t) x) =
      ∫ y, ∑ j : Entry, kernel S ρ t y j * Q (total (t*ρ⁻¹) y) j.1 j.2 := by
  have hf (x : Point 2) (_ : x ∈ Set.univ) :
      HasFDerivWithinAt (total (t*ρ⁻¹)) (fderiv ℝ (total (t*ρ⁻¹)) x) Set.univ x :=
    (h.close.smooth.differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt
  have he := integral_image_eq_integral_abs_det_fderiv_smul volume
    MeasurableSet.univ hf (h.close.bijective.1.injOn) (work Q (rigid S ρ t))
  rw [Set.image_univ,Set.range_eq_univ.mpr h.close.bijective.2,
    setIntegral_univ,setIntegral_univ] at he
  exact he.trans (integral_congr_ae (.of_forall fun y => (kernel_work S ρ t Q y).symm))

theorem Slotted.addOne (hq : Slotted G s ρ t Q) (h : Ready ρ t)
    (hh : Packing.History fraction s) (hr : Reached s) (y : Point 2) :
    Packing.addOne (extend (cut G)) s t (kernel (sites s) ρ t) y =
      ∑ j : Entry, kernel (sites s) ρ t y j * Q (total (t*ρ⁻¹) y) j.1 j.2 := by
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_eq_mul]
  by_cases hz : Zone (sites s) y
  · by_cases ha : Admits fraction (sites s) y
    · have hy := hr.zone hh hz
      rw [extend_eq ((inside_cons j).mpr ⟨hy,hr.inside hh⟩),
        cut_eq (reached_cons.mpr ⟨hr,hz⟩),hq.value y hy (ha.new fraction_pos),
        (agreement hy ρ t).self_of_nhds]
    rw [kernel_flat h ha,zero_mul,zero_mul]
  rw [kernel_zone h hz,zero_mul,zero_mul]

theorem Slotted.measurable (hq : Slotted G s ρ t Q) (h : Ready ρ t) :
    AEStronglyMeasurable (fun y => ∑ j : Entry,
      kernel (sites s) ρ t y j * Q (total (t*ρ⁻¹) y) j.1 j.2) area := by
  refine ContinuousOn.aestronglyMeasurable (fun y hy => ?_) measurable_region
  apply ContinuousAt.continuousWithinAt
  by_cases hs : y ∈ sites s
  · refine (continuousAt_const (y := (0:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds y
      (mul_pos fraction_pos (Packing.radius_pos (sites s) y))] with z hz
    exact Finset.sum_eq_zero fun j _ => by
      rw [kernel_flat h (fun he => (Metric.mem_ball.mp hz).not_ge (he y hs)),zero_mul]
  have hQ : ContinuousAt (fun z => Q (total (t*ρ⁻¹) z)) y := by
    refine ContinuousAt.comp' ?_ h.close.smooth.continuous.continuousAt
    rw [(agreement hy ρ t).self_of_nhds]
    exact hq.continuous y hy hs
  exact tendsto_finsetSum Finset.univ fun j _ =>
    (((kernel_continuous h _ j).continuousAt).mul
      ((continuousAt_pi.mp (continuousAt_pi.mp hQ j.1)) j.2)).tendsto

theorem inserts :
    ∃ L > (0:ℝ), ∀ ρ > (0:ℝ), (∀ t ∈ Set.Icc (0:ℝ) 1, Ready ρ t) → ∀ G : Slots → ℝ → ℝ,
      (∀ s, Valid s → Reached s → ∀ t ∈ Set.Icc (0:ℝ) 1, ∃ Q : Point 2 → Tensor,
        Slotted G s ρ t Q ∧ HasDerivAt (G s) (∫ y, work Q (rigid (sites s) ρ t) y) t) →
      Inserts L ρ (cut G) := by
  obtain ⟨L,hL,ha⟩ := active
  refine ⟨L,hL,fun ρ hρ hready G hG s hs t ht => ?_⟩
  have h := hready t ht
  by_cases hr : Reached s
  · obtain ⟨Q,hq,hd⟩ := hG s hs hr t ht
    refine ⟨_,ha ρ hρ t h s hs.1 hr,?_,?_⟩
    · rw [funext (hq.addOne h hs.1 hr)]
      exact hq.measurable h
    rw [extend_eq hs.2,cut_eq hr]
    refine hd.congr_deriv ?_
    rw [change h,integral_congr_ae (.of_forall (hq.addOne h hs.1 hr))]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_).symm
    exact Finset.sum_eq_zero fun j _ => by
      rw [kernel_zone h (fun hz => hy (hr.zone hs.1 hz)),zero_mul]
  have hz (y : Point 2) (j : Entry) : extend (cut G) ((y,j)::s) t = 0 := by
    unfold Shell.extend
    split_ifs
    · rw [cut,ite_eq_right (fun hh => hr (reached_cons.mp hh).1)]
    · rfl
  have ho : Packing.addOne (extend (cut G)) s t (fun _ _ => 0) = fun _ => 0 := by
    ext y
    simp only [Packing.addOne,zero_smul,Finset.sum_const_zero]
  refine ⟨fun _ _ => 0,.of_forall fun y => ⟨?_,fun _ _ => rfl⟩,?_,?_⟩
  · simpa only [abs_zero,Finset.sum_const_zero] using (div_pos hL hρ).le
  · rw [ho]
    exact aestronglyMeasurable_const
  rw [ho,integral_zero,extend_eq hs.2,cut,ite_eq_right hr]
  exact hasDerivAt_const _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Flow
end
