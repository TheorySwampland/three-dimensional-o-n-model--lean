module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Position.Travel
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Frequency.Pair
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Ultra.Adjoint
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone.Position

open Filter MeasureTheory StatisticalMechanics UniqueCFT.Entropy
open NonGaussian (betaChi)
open Scaling.Equator.Plane (place)
open Scaling.Equator.Plane.Bridge (place_zero)
open Scaling.Equator.Loop.Time.Light
open Scaling.Equator.Loop.Time.Light.Plane (family)
open scoped InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} (hν : IsFreeBoundaryState betaChi ν)

def motionRows (d : ℕ → Sweep.Site) : Ultra.operators (family ν) :=
  ⟨fun n => transport hν (d n),1,fun n => spatial_opNorm_le hν (place (d n)) (place_zero (d n))⟩

/-- Translate every section by the displacement assigned to its row. -/
def ride (d : ℕ → Sweep.Site) (ξ : Ultra.sections (family ν)) : Ultra.sections (family ν) :=
  Ultra.act (motionRows hν d) ξ

theorem ride_apply (d : ℕ → Sweep.Site) (ξ : Ultra.sections (family ν)) (n : ℕ) :
    (ride hν d ξ).val n = transport hν (d n) (ξ.val n) := rfl

/-- The row-dependent spatial translations on the completed whole-plane ultraproduct. -/
def motion (U : Ultrafilter ℕ) (d : ℕ → Sweep.Site) : Ray.Ambient ν U →L[ℂ] Ray.Ambient ν U :=
  Ultra.operator U (motionRows hν d)

theorem motion_vector (U : Ultrafilter ℕ) (d : ℕ → Sweep.Site) (ξ : Ultra.sections (family ν)) :
    motion hν U d (Ultra.vector U ξ) = Ultra.vector U (ride hν d ξ) :=
  Ultra.operator_vector U (motionRows hν d) ξ

private theorem place_add (d e : Sweep.Site) : place (d + e) = place d + place e := by
  funext i
  fin_cases i <;> simp [place]

private theorem transport_add (d e : Sweep.Site) :
    transport hν (d+e) = transport hν d * transport hν e := by
  unfold transport
  rw [spatial_add]
  congr 1
  exact place_add d e

theorem motion_add (U : Ultrafilter ℕ) (d e : ℕ → Sweep.Site) :
    motion hν U (d+e) = motion hν U d * motion hν U e :=
  Ultra.operator_mul U (.of_forall fun n => transport_add hν (d n) (e n))

theorem motion_zero (U : Ultrafilter ℕ) : motion hν U 0 = 1 := by
  apply Ultra.operator_one U
  refine .of_forall fun n => ?_
  change spatial hν (place (0 : Sweep.Site)) _ = 1
  have hp : place (0 : Sweep.Site) = 0 := by funext i; fin_cases i <;> simp [place]
  simpa only [hp] using (spatial_zero hν)

theorem motion_star (U : Ultrafilter ℕ) (d : ℕ → Sweep.Site) :
    star (motion hν U d) = motion hν U (-d) := by
  symm
  exact Ultra.operator_adjoint U (.of_forall fun n => (transport_star hν (d n)).symm)

theorem motion_norm (U : Ultrafilter ℕ) (d : ℕ → Sweep.Site) : ‖motion hν U d‖ ≤ 1 :=
  Ultra.norm_operator U (A := motionRows hν d) zero_le_one
    (.of_forall fun n => spatial_opNorm_le hν (place (d n)) (place_zero (d n)))

theorem motion_smooth (U : Ultrafilter ℕ) (d : ℕ → Sweep.Site) (l : ℕ → ℕ) :
    Commute (motion hν U d) (Ray.smooth hν U l) :=
  Ultra.operator_commute U (X := motionRows hν d)
    (Y := Plane.wholePower (Plane.step hν) (Plane.step_norm hν) l)
    (.of_forall fun n => (transport_step hν (d n)).pow_right (l n))

theorem motion_axis (U : Ultrafilter ℕ) (i : Fin 2) (b : Bool) (p : ℕ → ℕ) :
    motion hν U (fun n => offset2 i b (p n)) = Ray.move hν U i b p := by
  apply Ultra.operator_ext U
  intro ξ
  rw [motion_vector,move_vector]
  apply congrArg (Ultra.vector U)
  exact Subtype.ext rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone.Position
end
