module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Cone.Position.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Cone.Ray.Translate
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Frequency.Pair
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Ultra.Adjoint
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Position.Signed
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Position.Motion
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Vary the spatial displacement from row to row. After a positive
heat gap the resulting motion is Lipschitz in lattice units divided
by the physical scale of each row. -/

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

open Recovery.Plane.Cone.Position (place_add natPart_le split_norm)

private theorem transport_add (β : Band) (d e : Sweep.Site) :
    transport β (d+e) = transport β d * transport β e := by
  unfold transport
  rw [spatial_add]
  congr 1
  exact place_add d e

variable (τ : ℕ → Band)

def travel (i : Fin 2) (b : Bool) (p : ℕ → ℕ) (ξ : Ultra.sections (family τ)) :
    Ultra.sections (family τ) :=
  ⟨fun n => transport (τ n) (offset2 i b (p n)) (ξ.val n), by
    obtain ⟨C,hC⟩ := ξ.property
    exact ⟨C,fun n => by simpa only [transport,spatial_norm] using hC n⟩⟩

theorem travel_apply (i : Fin 2) (b : Bool) (p : ℕ → ℕ) (ξ : Ultra.sections (family τ)) (n : ℕ) :
    (travel τ i b p ξ).val n = transport (τ n) (offset2 i b (p n)) (ξ.val n) := rfl

theorem move_vector (U : Ultrafilter ℕ) (i : Fin 2) (b : Bool) (p : ℕ → ℕ)
    (ξ : Ultra.sections (family τ)) :
    Ray.move τ U i b p (Ultra.vector U ξ) = Ultra.vector U (travel τ i b p ξ) := by
  rw [Ray.move,Ray.raiseTo,Ultra.operator_vector]
  apply congrArg (Ultra.vector U)
  apply Subtype.ext
  funext n
  change (Ray.turn (τ n) i b ^ p n) (ξ.val n) = _
  rw [turn_pow,travel_apply]
def motionRows (d : ℕ → Sweep.Site) : Ultra.operators (family τ) :=
  ⟨fun n => transport (τ n) (d n),1,fun n => spatial_opNorm_le (τ n) (place (d n)) (place_zero (d n))⟩

/-- Translate every section by the displacement assigned to its row. -/
def ride (d : ℕ → Sweep.Site) (ξ : Ultra.sections (family τ)) : Ultra.sections (family τ) :=
  Ultra.act (motionRows τ d) ξ

theorem ride_apply (d : ℕ → Sweep.Site) (ξ : Ultra.sections (family τ)) (n : ℕ) :
    (ride τ d ξ).val n = transport (τ n) (d n) (ξ.val n) := rfl

/-- The row-dependent spatial translations on the completed whole-plane ultraproduct. -/
def motion (U : Ultrafilter ℕ) (d : ℕ → Sweep.Site) : Ray.Ambient τ U →L[ℂ] Ray.Ambient τ U :=
  Ultra.operator U (motionRows τ d)

theorem motion_vector (U : Ultrafilter ℕ) (d : ℕ → Sweep.Site) (ξ : Ultra.sections (family τ)) :
    motion τ U d (Ultra.vector U ξ) = Ultra.vector U (ride τ d ξ) :=
  Ultra.operator_vector U (motionRows τ d) ξ

theorem motion_add (U : Ultrafilter ℕ) (d e : ℕ → Sweep.Site) :
    motion τ U (d+e) = motion τ U d * motion τ U e :=
  Ultra.operator_mul U (.of_forall fun n => transport_add (τ n) (d n) (e n))

theorem motion_zero (U : Ultrafilter ℕ) : motion τ U 0 = 1 := by
  apply Ultra.operator_one U
  refine .of_forall fun n => ?_
  change spatial (τ n) (place (0 : Sweep.Site)) _ = 1
  have hp : place (0 : Sweep.Site) = 0 := by funext i; fin_cases i <;> simp [place]
  simpa only [hp] using (spatial_zero (τ n))

theorem motion_star (U : Ultrafilter ℕ) (d : ℕ → Sweep.Site) :
    star (motion τ U d) = motion τ U (-d) := by
  symm
  exact Ultra.operator_adjoint U (.of_forall fun n => (transport_star (τ n) (d n)).symm)

theorem motion_norm (U : Ultrafilter ℕ) (d : ℕ → Sweep.Site) : ‖motion τ U d‖ ≤ 1 :=
  Ultra.norm_operator U (A := motionRows τ d) zero_le_one
    (.of_forall fun n => spatial_opNorm_le (τ n) (place (d n)) (place_zero (d n)))

theorem motion_smooth (U : Ultrafilter ℕ) (d : ℕ → Sweep.Site) (l : ℕ → ℕ) :
    Commute (motion τ U d) (Ray.smooth τ U l) :=
  Ultra.operator_commute U (X := motionRows τ d)
    (Y := wholePower τ l)
    (.of_forall fun n => (transport_step (τ n) (d n)).pow_right (l n))

theorem motion_axis (U : Ultrafilter ℕ) (i : Fin 2) (b : Bool) (p : ℕ → ℕ) :
    motion τ U (fun n => offset2 i b (p n)) = Ray.move τ U i b p := by
  apply Ultra.operator_ext U
  intro ξ
  rw [motion_vector,move_vector]
  apply congrArg (Ultra.vector U)
  exact Subtype.ext rfl
theorem motion_lipschitz {U : Ultrafilter ℕ} {t : ℕ → ℝ}
    (ht : Tendsto t U atTop) {s C : ℝ} (hs : 0 < s) (hc : 0 ≤ C)
    {d : ℕ → Sweep.Site} (hd : ∀ᶠ n in U, ∀ i, |(d n i:ℝ)| ≤ C * Real.exp (t n)) :
    ‖(1-motion τ U ((2:ℕ) • d)) * Ray.smooth τ U (Light.Plane.count t s)‖ ≤
      1048576 * C / s := by
  let part (i : Fin 2) (b : Bool) (n : ℕ) := if b then (d n i).toNat else (-d n i).toNat
  let shift (i : Fin 2) (b : Bool) (n : ℕ) := offset2 i b (part i b n)
  let H := Ray.smooth τ U (Light.Plane.count t s)
  have hdecomp : (2:ℕ) • d = (shift 0 true+shift 0 false)+(shift 1 true+shift 1 false) := by
    rw [two_nsmul]
    funext n i
    have h (j : Fin 2) : d n j+d n j = 2*((d n j).toNat:ℤ) + -(2*((-d n j).toNat:ℤ)) := by
      linarith only [Int.toNat_sub_toNat_neg (d n j)]
    fin_cases i
    · simpa [shift,part,offset2] using h 0
    · simpa [shift,part,offset2] using h 1
  have haxis (i : Fin 2) (b : Bool) :
      ‖(1-motion τ U (shift i b))*H‖ ≤ 262144 * C / s := by
    change ‖(1-motion τ U (fun n => offset2 i b (part i b n)))*H‖ ≤ _
    rw [motion_axis]
    apply Ray.move_lipschitz τ i b ht hs hc
    filter_upwards [hd] with n hn
    cases b
    · exact (natPart_le (-d n i)).trans (by simpa only [Int.cast_neg,abs_neg] using hn i)
    · exact (natPart_le (d n i)).trans (hn i)
  have hsplit (a b : ℕ → Sweep.Site) :
      ‖(1-motion τ U (a+b))*H‖ ≤ ‖(1-motion τ U a)*H‖ + ‖(1-motion τ U b)*H‖ := by
    rw [motion_add]
    exact split_norm _ _ _ (motion_norm τ U a)
  let hpair (i : Fin 2) := (hsplit (shift i true) (shift i false)).trans
    (add_le_add (haxis i true) (haxis i false))
  change ‖(1-motion τ U ((2:ℕ) • d))*H‖ ≤ _
  rw [hdecomp]
  exact (((hsplit _ _).trans (add_le_add (hpair 0) (hpair 1))).trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Cone.Position
end
