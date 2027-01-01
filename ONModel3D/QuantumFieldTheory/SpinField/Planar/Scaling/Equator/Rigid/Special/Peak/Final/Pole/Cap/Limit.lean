module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pole.Cap.Shrinking
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pole.Cap.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Contract.Limit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pass to the spherical law at each fixed curvature through shrinking cap tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pole.Cap

open Critical NonGaussian Real Set Filter MeasureTheory Stress.Fixed
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame cut_mem cut_one)
open Source.Motion (D D_pos)
open Source.Lattice (chartDecay chartDecay_pos Window)
open QFTInfra.Foundation (Point radius)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : Frame} {w : Window}
    {s t E B C R d h : ℝ} {x y c : Point 2}

variable {i k : Site}

open Equator.Quiet.Sphere.Probe (mean)
open Equator.Quiet.Sphere.Probe.Box (weights axial axial_eq axial_limit)
open Stress.Fixed.Construction.Response (mesh mesh_val)
open Grid (loc coeff)
variable {Ω : Finset Site} {L : ℝ}


open Equator.Quiet.Sphere (calibrate)
open Rigid.Special (primaryLaws)
open Critical.Interaction

theorem limit (hν : IsFreeBoundaryState betaChi ν) {S : LatticeFamily}
    (hS : IsRawField S) {p : RealTest} (hp : p ≠ 0) {P : FieldLaw 2}
    (hP : P ∈ primaryLaws ν S p) {T F : ℕ → ℝ}
    (ht : Tendsto T atTop atTop)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S p)
      (mesh (Equator.Quiet.Profile.width (T i)))) atTop (𝓝 P))
    (hs : 0 < s) (hf : ∀ i, 0 < F i) (hfar : Tendsto F atTop atTop) :
    Tendsto (fun i => codim ν (T i) * Grid.raw hν (T i) (hf i) s) atTop
      (𝓝 (limitProfile hν hS hp P s)) := by
  obtain ⟨hsc,hc⟩ := hP.2.choose_spec
  have ha := (calibrate hν hS hp hP.1 hsc).1
  obtain ⟨B,hb⟩ := Optics.constants hν
  obtain ⟨C,_,hu⟩ := Grid.comparison hν
  let E := max 1 (max s s⁻¹)
  have g : Optics.Range E s :=
    ⟨le_max_left ..,hs,(le_max_left ..).trans (le_max_right ..),
      (le_max_right ..).trans (le_max_right ..)⟩
  unfold limitProfile
  rw [dite_eq_left hP]
  refine shrinking (Contract.massRatio_limit ha hs) (B*(C*Spot.price B E)) ?_
  filter_upwards [eventually_ge_atTop (side s),eventually_ge_atTop (4:ℝ)] with L hL h₄
  have hM := Contract.mass_limit hν hS hp hP.1 hsc ht hl hs hL
  have hZ := Contract.magnetic_limit hν hS hp hP.1 hsc hc ht hl hs hL
    (R := fun i _ => F i) (fun i _ => hf i) hfar
  have hp₀ := zero_lt_one.trans_le (Contract.massRatio_bound ha hs hL).1
  refine ⟨_,hZ.div hM hp₀.ne',?_⟩
  have hL₀ := Contract.length_pos hL
  have hd : 2/L ∈ Ioc (0:ℝ) (1/2) := ⟨by positivity,
    (div_le_iff₀ hL₀).mpr (by linarith only [h₄])⟩
  filter_upwards [hM.eventually (lt_mem_nhds hp₀),hfar.eventually_ge_atTop L] with i hi hfi
  have hv := Contract.capVolume_pos hs hL
  have hm : 0 < Contract.mass (T i) (Contract.cap hν (T i) hs hL) := by
    have he := (lt_div_iff₀ hv).mp hi
    rw [zero_mul] at he
    exact he
  have hh : 2 ≤ L*(2/L) := by rw [mul_comm,div_mul_cancel₀ _ hL₀.ne']
  have hr : 1 ≤ (2/L)*F i := by
    rw [mul_comm]
    exact one_le_two.trans (hh.trans (mul_le_mul_of_nonneg_right hfi hd.1.le))
  have he := cap_bound (t := T i) hb g hS (hf i) hd hr hL hh hu
  exact (normalize hm hv (hb.slope _) he).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pole.Cap
end
