module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Cone.Ray.Orient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Position.Basic
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Position.Bit
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Position.Travel

/-! Translate a time-zero digit and its infinite-volume cylinder
by the same amount. The motion commutes with the row clock. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Cone.Position

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane.Bridge (Config)
open Length (Band)
open scoped Topology InnerProductSpace

open UniqueCFT.Entropy
open Equator.Plane (Bit place data)
open Equator.Plane.Bridge (Row place_zero)
open Recovery.Plane.Cone.Position (slide offset2)

open Equator.Plane.Bridge (row_weight measurable_hit)
open Recovery.Plane (face)
open Recovery.Plane.Cone (transverse_plane)
open Recovery.Plane.Cone.Position (hit_slide place_neg place_single)
open Light.Plane (atom atom_ae)

variable (β : Band)
local notation "μ" => ProbabilityMeasure.toMeasure (XY.freeState β)

theorem invariant (d : Sweep.Site) : CylinderInvariant (data (XY.freeState β)) (slide d) := by
  intro s x
  rw [← cylinder_relabel, row_weight, row_weight, hit_slide]
  simp only [measureReal_def]
  rw [(shift_preserves β (place d)).measure_preimage (measurable_hit x).nullMeasurableSet]

theorem atom_slide (d : Sweep.Site) {s : Finset Bit} (x : Row s) :
    spatial β (place d) (place_zero d) (atom (XY.freeState β) x) =
      atom (XY.freeState β) (relabel (slide d) s x) := by
  apply Subtype.ext
  apply Lp.ext
  have hp := shift_preserves β (place d)
  filter_upwards [spatial_ae β (place d) (place_zero d) (atom (XY.freeState β) x),
    hp.quasiMeasurePreserving.ae_eq_comp (atom_ae (XY.freeState β) x),
    atom_ae (XY.freeState β) (relabel (slide d) s x)] with σ h₁ h₂ h₃
  rw [h₁,h₃]
  simp only [Function.comp_apply] at h₂ ⊢
  rw [h₂,hit_slide]
  rfl
def transport (d : Sweep.Site) : Whole β →L[ℂ] Whole β :=
  spatial β (place d) (place_zero d)

theorem transport_atom {s : Finset Bit} (d : Sweep.Site) (x : Row s) :
    transport β d (atom (XY.freeState β) x) = atom (XY.freeState β) (relabel (slide d) s x) :=
  atom_slide β d x

theorem transport_star (d : Sweep.Site) : star (transport β d) = transport β (-d) := by
  rw [transport,ContinuousLinearMap.star_eq_adjoint,spatial_adjoint,transport]
  congr 1
  exact (place_neg _).symm

theorem transport_neg (d : Sweep.Site) : transport β d * transport β (-d) = 1 := by
  rw [transport,transport,spatial_add]
  simp only [place_neg,add_neg_cancel,spatial_zero]

theorem transport_step (d : Sweep.Site) : Commute (transport β d) (Surface.Plane.step β) :=
  spatial_step β (place d) (place_zero d)

theorem transport_inner (d : Sweep.Site) (x y : Whole β) :
    ⟪transport β d x,y⟫_ℂ = ⟪x,transport β (-d) y⟫_ℂ := by
  rw [← transport_star,ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right]

theorem transport_vacuum (d : Sweep.Site) :
    transport β d (UniqueCFT.Entropy.Planar.vacuum face μ) =
      UniqueCFT.Entropy.Planar.vacuum face μ := by
  apply Subtype.ext
  apply Lp.ext
  have hs := shift_preserves β (place d)
  have h := UniqueCFT.Entropy.Planar.vacuum_ae face μ
  exact ((spatial_ae β (place d) (place_zero d) _).trans
    (hs.quasiMeasurePreserving.ae_eq_comp h)).trans h.symm
theorem turn_pow (i : Fin 2) (b : Bool) (k : ℕ) :
    (Ray.turn β i b)^k = transport β (offset2 i b k) := by
  let a : ℤ := if b then 2 else -2
  have ht : Ray.turn β i b =
      spatial β (Pi.single i.succ a) (transverse_plane i a) := by
    cases b
    · change star (Cone.U β i ^ 2) = spatial β (Pi.single i.succ (-2)) _
      rw [Cone.U_sq,ContinuousLinearMap.star_eq_adjoint,spatial_adjoint]
      congr 1
      rw [Pi.single_neg]
    · exact Cone.U_sq β i
  rw [ht,spatial_pow,transport,offset2]
  congr 1
  rw [place_single]
  funext j
  by_cases hj : j = i.succ
  · subst j
    cases b <;> simp [a,Pi.smul_apply,mul_comm]
  · simp [Pi.smul_apply,Pi.single_eq_of_ne hj]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Cone.Position
end
