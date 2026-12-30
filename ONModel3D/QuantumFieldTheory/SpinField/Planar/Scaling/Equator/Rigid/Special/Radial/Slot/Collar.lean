module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Slot.Differential
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Flux.Ward
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The outer cutoff contributes a single charge. This calculation
uses only the collar where both the extra stress and the original
configuration fit below the common plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Forecast

open QFTInfra.Foundation Critical NonGaussian MeasureTheory Filter Metric
open Selection.Network.Mobius (Table)
open Selection.Network.Eliminate.Origin.Cap
open Selection.Network.Eliminate.Origin.Cap.Traction
open Selection.Threshold (Fiber)
open Thermal.Exclusion.Detection.Positive.Cross (Frame)
open Thermal.Dose.Transport.Physical (Heats)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open Equator.Peak.Wall.Width (Reading)
open Planar.Stress.Fixed (Observable IsBoundedObservable prediction)
open scoped Topology InnerProductSpace

namespace Experiment

variable {u : Ultrafilter ℕ} {P : Fiber} [CompleteSpace P.E]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (E : Experiment u P H) {n : ℕ} {z : Config 2 n} {v : ℝ → H} {x : H}
    {B t a : ℝ} {Λ : Table →ₗ[ℝ] ℝ}

open Thermal.Exclusion.Delete.Exterior hiding cut
open Thermal.Exclusion.Delete.Exterior.Shell (Slots Entry Valid)
open Thermal.Exclusion.Delete.Exterior.Shell.Flow (Ready chart)
open Window (point centre extent budget probes)
open Packing (sites)

variable {ρ D L e : ℝ} {s : Slots}

open Thermal.Exclusion.Delete.Exterior.Shell (region velocity)
open Thermal.Exclusion.Delete.Exterior.Shell.Flow (agreement inner_fixed shear)
open Thermal.Exclusion.Delete.Exterior.Shell.Flow renaming work → shearWork
open Planar.Stress (Tensor)
open Planar.Stress.Fixed (contraction)
open scoped ContDiff

variable {y : Point 2}

open Flux (charge density enlarge enlarge_one enlarge_smooth enlarge_compact enlarge_slope)
open Thermal.Exclusion.Delete.Exterior.Shell.Flow (velocity_smooth killing shear_pair symmetric_sum)
open Planar.Stress.WardFlux (jac)
open Travel (field)

variable {V : Point 2 → Point 2} {η : Fin n → Mark} {T : Point 2 → Tensor} {d : ℝ}

theorem enlarge_bound (hd : 0 < d) (hy : y ∈ tsupport (enlarge d)) : ‖y‖ ≤ 2*d := by
  have he : tsupport (enlarge d) ⊆ closedBall 0 (2*d) := by
    refine closure_minimal (fun x hx => ?_) isClosed_closedBall
    have h : d⁻¹ • x ∈ tsupport ⇑Flux.disc := subset_tsupport _ hx
    rw [Flux.disc.tsupport_eq,mem_closedBall,dist_zero_right,norm_smul,
      Real.norm_of_nonneg (inv_pos.mpr hd).le,inv_mul_le_iff₀ hd] at h
    rw [mem_closedBall,dist_zero_right,mul_comm]
    exact h
  simpa only [mem_closedBall,dist_zero_right] using he hy

theorem split_work (he : Flux.Ends V a L) (hd : 0 < d) (hl : L < d)
    (hT : d ≤ ‖y‖ → ‖y‖ ≤ 2*d → (T y).IsSymm ∧ (T y).trace = 0) :
    shearWork T (fun u => enlarge d u • V u) y =
      shearWork T V y + density T (velocity a) (enlarge d) y := by
  by_cases hy : ‖y‖ < d
  · have hu := enlarge_one hd hy
    have hg : (fun u => enlarge d u • V u) =ᶠ[𝓝 y] V :=
      hu.mono fun u hu' => (congrArg (· • V u) hu').trans (one_smul ℝ _)
    simp [shearWork,Flow.shear_congr hg,density,hu.fderiv_eq]
  have hv := he.nearby (hl.trans_le (not_lt.mp hy))
  have hz : shearWork T V y = 0 := by
    simp [shearWork,Flow.shear_congr hv,Flow.shear_killing (killing a),contraction]
  rw [hz,zero_add]
  by_cases hc : y ∈ tsupport (enlarge d)
  · obtain ⟨hs,ht⟩ := hT (not_lt.mp hy) (enlarge_bound hd hc)
    have hg : (fun u => enlarge d u • V u) =ᶠ[𝓝 y] fun u => enlarge d u • velocity a u :=
      hv.mono fun u hu => congrArg (enlarge d u • ·) hu
    have hp (W : Point 2 → Point 2) : shearWork T W y = Flux.power T W y := by
      rw [shearWork,shear_pair hs ht]
      exact (symmetric_sum hs (jac W y)).symm
    rw [shearWork,Flow.shear_congr hg]
    refine (hp (fun u => enlarge d u • velocity a u)).trans ?_
    rw [Flux.power_product _ (velocity_smooth a) (enlarge_smooth d),
      Flux.power_killing (H := T) hs ht (killing a),mul_zero,add_zero]
  have hp : y ∉ tsupport (shear (fun u => enlarge d u • V u)) :=
    fun h => hc (tsupport_smul_subset_left (enlarge d) V (shear_support _ h))
  have hh : y ∉ tsupport (density T (velocity a) (enlarge d)) :=
    fun h => hc (tsupport_fderiv_subset ℝ (Flux.density_support _ _ _ h))
  simp [shearWork,image_eq_zero_of_notMem_tsupport hp,contraction,image_eq_zero_of_notMem_tsupport hh]

theorem continuous_response (h : E.Clear t (Fin.cons y z)) (η : Fin n → Mark) (x : H) :
    ContinuousAt (E.response t η z x) y :=
  (E.response_continuous η x h).comp (x := y)
    (f := fun q => ((z,x),q)) (continuous_const.prodMk continuous_id).continuousAt

theorem work_integrable (hV : ContDiff ℝ ∞ V) (he : Flux.Ends V a L)
    (hs : ∀ y ∈ tsupport (shear V), E.Clear t (Fin.cons y z)) (η : Fin n → Mark) (x : H) :
    Integrable (shearWork (E.response t η z x) V) := by
  refine Continuous.integrable_of_hasCompactSupport (continuous_iff_continuousAt.mpr fun y => ?_)
    (HasCompactSupport.intro he.compact.isCompact ?_)
  · by_cases hy : y ∈ tsupport (shear V)
    · have ht := E.continuous_response (hs y hy) η x
      unfold shearWork contraction
      refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
      exact (continuousAt_pi.mp (continuousAt_pi.mp ht i) j).mul
        (Flow.shear_continuous hV i j).continuousAt
    refine (continuousAt_const (y := (0:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with q hq
    simp [shearWork,contraction,hq]
  · intro y hy
    simp [shearWork,contraction,image_eq_zero_of_notMem_tsupport hy]

theorem split_action (hV : ContDiff ℝ ∞ V) (he : Flux.Ends V a L) (hd : 0 < d) (hl : L < d)
    (hs : ∀ y ∈ tsupport (shear V), E.Clear t (Fin.cons y z))
    (hc : ∀ y, d ≤ ‖y‖ → ‖y‖ ≤ 2*d → E.Clear t (Fin.cons y z)) (η : Fin n → Mark) (x : H) :
    E.action t η z x (shear (fun u => enlarge d u • V u)) =
      E.action t η z x (shear V) + charge (E.response t η z x) (velocity a) (enlarge d) := by
  have hi : Integrable (density (E.response t η z x) (velocity a) (enlarge d)) := by
    refine (Flux.density_continuous (enlarge_smooth d) (velocity_smooth a).continuous
      (fun y hy => E.continuous_response (hc y (enlarge_slope hd hy)
        (enlarge_bound hd (tsupport_fderiv_subset ℝ hy))) η x)).integrable_of_hasCompactSupport ?_
    exact ((enlarge_compact hd).fderiv ℝ).isCompact.of_isClosed_subset
      (isClosed_tsupport _) (Flux.density_support _ _ _)
  let T := E.response t η z x
  change (∫ y, shearWork T (fun u => enlarge d u • V u) y) =
    (∫ y, shearWork T V y) + ∫ y, density T (velocity a) (enlarge d) y
  rw [← integral_add (E.work_integrable hV he hs η x) hi]
  exact integral_congr_ae (.of_forall fun y => split_work he hd hl fun hy hy' =>
    ⟨E.response_symm η (hc y hy hy') x,E.response_trace η (hc y hy hy') x⟩)

omit [CompleteSpace H] [CompleteSpace P.E] in
theorem collar_clear (hz : E.Clear t z) (hd : 10*(2*E.b) < d)
    (ho : ∀ i, ‖z i‖ < d) (ht : 128*d < t) (h : d ≤ ‖y‖) (h' : ‖y‖ ≤ 2*d) :
    E.Clear t (Fin.cons y z) := by
  refine ⟨hz.1,Flux.free_far hz.2.1 hd ho h,?_⟩
  intro i
  cases i using Fin.cases with
  | zero =>
    rw [Fin.cons_zero]
    linarith only [ht,h']
  | succ i => exact hz.2.2 i

theorem shell_action (hz : E.Clear t z) (hV : Flux.Motion (2*E.b) E.Δ η z V 0)
    (he : Flux.Ends V a L) (hl : L < d) (hd : 10*(2*E.b) < d)
    (ho : ∀ i, ‖z i‖ < d) (ht : 128*d < t) (x : H) :
    E.action t η z x (shear V) + charge (E.response t η z x) (velocity a) (enlarge d) =
      fderiv ℝ (fun y => E.mixed t η y x) z (V ∘ z) := by
  have hd' : 0 < d := by linarith only [hd,E.positive]
  have hs : ∀ y ∈ tsupport (shear V), E.Clear t (Fin.cons y z) := by
    refine E.shear_clear hz hV ?_
    intro y hy
    have hy' : ‖y‖ ≤ L := le_of_not_gt fun h => Flux.locally_flat (he.nearby h) (killing a) hy
    linarith only [hy',hl,ht,hd']
  rw [← E.split_action hV.smooth he hd' hl hs (fun _ => E.collar_clear hz hd ho ht)]
  have hv := hV.restrict (enlarge_smooth d) (fun i => enlarge_one hd' (ho i))
  have hu : (fun u => enlarge d u • V u) ∘ z = V ∘ z := by
    funext i
    rw [Function.comp_apply,(enlarge_one hd' (ho i)).self_of_nhds,one_smul]
    rfl
  rw [E.compact hz hv (enlarge_compact hd').smul_right _ x,hu]
  · simp
  intro y hy
  have h := enlarge_bound hd' (tsupport_smul_subset_left (enlarge d) V (shear_support _ hy))
  linarith only [h,ht]

end Experiment
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Forecast
end
