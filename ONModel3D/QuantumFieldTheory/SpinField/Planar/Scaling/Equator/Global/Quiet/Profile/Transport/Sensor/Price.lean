module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Sensor.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Curl.Linear.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Source
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Linarith

/-! Product estimates are used at a fixed small fraction of
the wall radius. Magnetic normalization at the parent mesh
costs a constant independent of the sensor radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport

open Critical NonGaussian Filter Stress Stress.Fixed Stress.Fixed.Construction
open MeasureTheory QFTInfra.Foundation Mesh Response
open Selection.Observation.Estimate.Discrete.Common
open Equator.Trace.Source.Local.Report.External
open Response.Support (patch mem_patch)
open QFTInfra.LatticeMaximalCorrelation (shift)

variable {ν : Grid.Law} {n : ℕ} {h : ℝ} {x : Point 2}

open Thermal.Exclusion.Wall.Prediction (pin)
open Thermal.Exclusion.Wall.Response.Vector (spin_prediction_upper)
open Rigid.Special.WallFilter.Linear (shift_price)
open Response.Root (Scale)
variable {A α κ : ℝ}

theorem spin_price (hν : IsFreeBoundaryState betaChi ν) :
    ∃ C > (0:ℝ), ∀ᶠ n : ℕ in atTop,
      let z := varianceUnit ν (Threshold.twoPoint_nonneg hν)
      ∀ v ∈ box (3*tiny n), ∀ d, (z (mesh n)).val *
        prediction (shift v (spin d)) (inner n) ≤ C := by
  obtain ⟨H,hH,hp⟩ := pin Current.bounded_twist
  obtain ⟨B,hB,hb⟩ := spin_prediction_upper hν hH hp
  obtain ⟨C,hC,hc⟩ := Stokes.normalized hν
  obtain ⟨D,hD,hd⟩ := shift_price
  refine ⟨D*B*(C*16384),by positivity,?_⟩
  filter_upwards [room,tiny_tends.eventually hd] with n hr hs z v hv d
  let Z := (z (mesh n)).val
  have hz : 0 < Z := (z (mesh n)).property
  have he := hs hr.fits hv (coordinate_bounded 0 d) (spin_local d _)
  have ht : tiny n ≤ n := by have := hr.inner_le; have := hr.fits; omega
  have hq := hc hr.positive ht
  have hl : (n:ℝ)/tiny n ≤ 16384 := (div_le_iff₀ (Nat.cast_pos.mpr hr.positive)).mpr hr.ratio
  refine (mul_le_mul_of_nonneg_left
    (he.trans (mul_le_mul_of_nonneg_left (hb _ hr.positive d) hD.le)) hz.le).trans ?_
  rw [← mul_assoc D,mul_left_comm Z]
  exact mul_le_mul_of_nonneg_left (hq.trans (mul_le_mul_of_nonneg_left hl hC.le)) (by positivity)

theorem sensor_price (hν : IsFreeBoundaryState betaChi ν) :
    ∃ C > (0:ℝ), ∀ᶠ n : ℕ in atTop,
      let z := varianceUnit ν (Threshold.twoPoint_nonneg hν)
      ∀ {x : Point 2} {h : ℝ}, ‖x‖ ≤ 1/16384 → 0 < h → h ≤ 1/131072 → 1 ≤ n*h →
      ∀ d, let Y := signal z (mesh n) h x d
           IsBoundedObservable Y ∧ DependsOn Y (box (inner n) : Set Site) ∧
             prediction Y (inner n) ≤ C := by
  obtain ⟨C,hC,hc⟩ := spin_price hν
  obtain ⟨D,hD,hd⟩ := sensor_mass
  refine ⟨D*C,by positivity,?_⟩
  filter_upwards [room,hc,eventually_gt_atTop 0] with n hr hs hn z x h hx hh hu hℓ d Y
  have hm := hr.inside hu hx
  refine ⟨.of_continuous (continuous_signal ..),?_,?_⟩
  · have hb : (mesh n).val ≤ h := by
      rw [mesh_val hn,inv_le_iff_one_le_mul₀ (Nat.cast_pos.mpr hn)]
      linarith
    intro σ τ e
    have hfit : 3*tiny n ≤ inner n := by have := hr.fits; omega
    exact Support.signal_depends z x hh hb
      (color_agree (fun a ha => e a (Cut.box_subset hfit (hm ha))) d)
  unfold Y
  rw [signal_sum z hn hh hℓ]
  refine (prediction_finsetSum_le (inner n) _ (fun v =>
    ((coordinate_bounded 0 d).translate v).smul (weight n h x v * (z (mesh n)).val)) _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hd hn hh hℓ x) hC.le)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun v hv => ?_
  rw [prediction_smul,abs_mul,abs_of_pos (z (mesh n)).property,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hs v (hm hv) d) (abs_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport
end
