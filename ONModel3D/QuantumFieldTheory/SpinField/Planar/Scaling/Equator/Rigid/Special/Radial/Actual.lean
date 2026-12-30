module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Space
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation.Rescale
import Mathlib.Tactic.Linarith

/-! The lattice plane heat is the continuation of the physical translations.
It acts on smooth vectors and commutes with every translation. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial

open Filter Set MeasureTheory StatisticalMechanics NonGaussian
open Equator.Loop.Time
open Light.Plane (nested_le origin Hilbert)
open Recovery.Plane.Cone.Physical (translation translation_time)
open Axis.Dilation (along Continues)
open UniqueCFT.Geometry.Wedge (Motion)
open scoped Topology InnerProductSpace

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {R : ℝ × ℂ → Motion E}

theorem Shift.time_group (h : Shift R) : Group (time R) := by
  refine ⟨h.zero,fun s t => ?_⟩
  have he := h.add (s,0) (t,0)
  rwa [Prod.mk_add_mk,add_zero] at he

theorem Shift.time_strong (h : Shift R) : Strong (time R) :=
  fun v => (h.strong v).comp (continuous_id.prodMk continuous_const)

end

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {U : Ultrafilter ℕ}
    {W : Ultrafilter (ℕ × ℕ)} {t : ℕ → ℝ}
    (hν : IsFreeBoundaryState betaChi ν)
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (ht : Tendsto t U atTop)

local notation "v₀" => nested_le U hW
local notation "T" => translation hν hW ht
local notation "H" => Hilbert hν v₀ ht
local notation "P" => Lower.Surface.clockAxis hν v₀ ht
local notation "κ" => (fun a : ℝ => Light.Plane.time hν v₀ ht ((a:ℂ) * Complex.I))

theorem plane_continues : Continues P (along T Axis.Dilation.unit) := by
  intro s
  have hp : s • Axis.Dilation.unit = Lower.Surface.slice s 0 := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      simp [Axis.Dilation.unit,Lower.Surface.slice,UniqueCFT.Geometry.Wedge.ofSpaceTime]
  change Light.Plane.time hν v₀ ht s = (T).op (s • Axis.Dilation.unit)
  rw [hp,translation_time]

theorem plane_clock : Clock (time (travel T)) κ := by
  refine clock (plane_continues hν hW ht) (travel_shift T).time_group fun s v => ?_
  change (T).op (s • Axis.Dilation.unit + UniqueCFT.Geometry.Pulse.plane 0) v = (T).op (s • Axis.Dilation.unit) v
  rw [show UniqueCFT.Geometry.Pulse.plane 0 = 0 by simp [UniqueCFT.Geometry.Pulse.plane],add_zero]

theorem plane_symm (a : ℝ) (ha : 0 < a) (v w : H) :
    ⟪κ a v,w⟫_ℂ = ⟪v,κ a w⟫_ℂ :=
  ((plane_continues hν hW ht).symmetric ha.le v w).symm

theorem plane_commute (a : ℝ) (ha : 0 ≤ a) (p : ℝ × ℂ) (v : H) :
    κ a (travel T p v) = travel T p (κ a v) := by
  have hn (x : H) : ‖(T).op (place p) x‖ ≤ ‖x‖ := ((travel T p).norm_map x).le
  refine (((P).upper ((T).op (place p) v)).mono (hn v)).unique
    (((P).upper v).map ((T).op (place p)) hn) (fun s => ?_) (by simpa using ha)
  rw [plane_continues hν hW ht,Axis.Dilation.along_apply,Axis.Dilation.along_apply]
  rw [← mul_apply_eq_comp,← (T).add,← mul_apply_eq_comp,← (T).add,add_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial
