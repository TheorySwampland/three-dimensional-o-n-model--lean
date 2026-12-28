module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Front.Log
public import UniqueCFT.Entropy.Repair.Score
public import UniqueCFT.Entropy.Inner.Charge

/-! Identify the ordered charge at each point with the pressure lost
to the exterior test. The pressure before adding the test is exactly
the one used for a straight arm with relative length 2L/r. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Front

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot.Step.Apron (tube' W window_tube' window_W)
open UniqueCFT.Entropy.Sweep.Inner
open Arm.Slot (charge)

variable {L r M φ : ℝ} {P : Set ℂ} {z : ℂ} {S : Finset Sweep.Site → ℝ}

theorem environment (hp : Sweep.Window P) (hz : z ∉ P) (a : Circle) :
    Repair.environment P a z = sites (rootSample a z) P :=
  Finset.erase_eq_of_notMem (root_notMem hp hz a)

theorem score_integrable (hm : SiteBound S M) (hp : Sweep.Window P) (z : ℂ) :
    Integrable (fun a => Repair.score S P a z) orientation :=
  Integrable.of_bound
    ((Repair.measurable_score S hp).comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable M
    (.of_forall fun _ => by rw [Real.norm_eq_abs]; exact Repair.score_bound hm ..)

theorem outside (hL : 0 ≤ L) (hr : 0 < r) (hφ : φ ∈ Ioo 0 π) :
    point r φ ∉ tube' r L :=
  fun h => (time_point hL hr hφ).not_lt ((time_lt hr L).mp h).2

theorem gain_eq (hm : SiteBound S M) (hL : 0 ≤ L) (hr : 0 < r) (hφ : φ ∈ Ioo 0 π)
    (hp : Sweep.Window P) (hz : point r φ ∉ P) :
    gain S P L (point r φ) = Repair.pressure S (tube' r L) (point r φ) -
      Repair.pressure S (tube' r L ∪ P) (point r φ) := by
  have ht := window_tube' r L
  have hu := outside hL hr hφ
  have hv : point r φ ∉ tube' r L ∪ P := fun h => h.elim hu hz
  rw [gain,Repair.pressure,Repair.pressure,← integral_sub (score_integrable hm ht _)
    (score_integrable hm (ht.union hp) _)]
  apply integral_congr_ae
  filter_upwards with a
  rw [score,time_point hL hr hφ,siteGain_eq,Repair.score,Repair.score,
    environment ht hu,environment (ht.union hp) hv,sites_union ht.bounded hp.bounded]

theorem sites_shift (a : Circle) (r L φ : ℝ) :
    sites (rootSample a (point r φ)) (tube' r L) =
      sites (rootSample a (capPoint r (2*L) φ)) (tube r 0 (2*L)) := by
  ext i
  rw [mem_sites (window_tube' ..).bounded,mem_sites (window_tube ..).bounded,
    position_rootSample,position_rootSample,tube',mem_ofPred_eq,mem_tube,mem_tube]
  simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_im,
    Complex.ofReal_re,Complex.I_re,Complex.I_im,capPoint_re,capPoint_im,point,mul_one,
    mul_zero,sub_zero,zero_add,add_zero]
  rw [show (rotation a (embed i)).im + r*(cos φ-1) + r =
    (rotation a (embed i)).im + r*cos φ by ring]
  exact and_congr_right fun _ => and_congr (by constructor <;> intro h <;> linarith only [h])
    (by constructor <;> intro h <;> linarith only [h])

theorem straight (S : Finset Sweep.Site → ℝ) (hL : 0 ≤ L) (hr : 0 < r)
    (hφ : φ ∈ Ioo 0 π) :
    r^2 * sin φ * (rootMean S r - Repair.pressure S (tube' r L) (point r φ)) =
      capCharge S r (2*L/r) φ := by
  rw [capCharge,capDrop,div_mul_cancel₀ _ hr.ne',frontDensity,Repair.pressure]
  simp only [Repair.score,environment (window_tube' ..) (outside hL hr hφ),sites_shift,
    capTime_capPoint hr.le _ (Ioo_subset_Icc_self hφ)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Front
end
