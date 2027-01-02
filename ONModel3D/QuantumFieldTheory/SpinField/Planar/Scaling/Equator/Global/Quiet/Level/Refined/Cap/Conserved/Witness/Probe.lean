module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Witness.Raising
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Dyad.Constraint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Ray.Cancel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-! Displace either leg of a fixed small pair in the measurement plane. The two restrictions of the stress descendant differ by reflection and a minus sign. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Witness

open Critical QFTInfra.Foundation QFTInfra.CFT Filter
open Stress (Tensor magneticExtension)
open Stress.Geometry Stress.Insertion.Radial
open Stress.Visible.Spin (Family)
open Equator.Rigid (normalizedKernel)
open Selection.Letter.Packet.Field.Radial (System)
open Selection.Network.Eliminate.Origin.Cap.Traction (SpinTwo)
open scoped Topology ContDiff RealInnerProductSpace

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ r : ℝ} {m : Fin 2}
    {x : Config 2 2} {p : Point 2} {B : Tensor}
    {T : Family (Primary G Δ 3)} {Q : FieldLaw 2}
variable (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
local notation "G₀" => magneticExtension (normalizedKernel Q)


open Pulse (shift_zero shift_smooth)

def base : Point 2 := (1/4:ℝ) • axis 0

def probe := diameter base

theorem base_length : radius base = 1/4 := by
  rw [base,radius_smul (by norm_num : (0:ℝ) ≤ 1/4),axis_length,mul_one]

theorem base_ne : base ≠ 0 := by
  intro he
  have ht := base_length
  norm_num [he,radius] at ht

theorem coordinate_ne : Ray.coordinate base ≠ 0 := by
  norm_num [Ray.coordinate_apply,base,axis]

theorem probe_small : small probe := by
  refine ⟨diameter_good base_ne (by rw [base_length];norm_num),?_⟩
  intro i
  fin_cases i
  · change radius ((1/2:ℝ) • base) < 1/3
    rw [radius_smul (by norm_num : (0:ℝ) ≤ 1/2),base_length]
    norm_num
  change radius (-((1/2:ℝ) • base)) < 1/3
  rw [radius_neg,radius_smul (by norm_num : (0:ℝ) ≤ 1/2),base_length]
  norm_num

theorem probe_flat (i : Fin 2) (p : Point 2) (hp : p 2 = 0) : flat (Pulse.shift probe i p) := by
  intro j
  fin_cases i <;> fin_cases j <;> simp [Pulse.shift,probe,diameter,base,axis,hp]

theorem probe_sum (i : Fin 2) (p : Point 2) : sum (Pulse.shift probe i p) = p 0 := by
  fin_cases i <;> simp [sum,Pulse.shift,probe,diameter]

theorem first (p : Point 2) : diff (Pulse.shift probe 0 p) = base+p := by
  simp [diff,Pulse.shift,probe,diameter]
  module

theorem second (p : Point 2) : diff (Pulse.shift probe 1 p) = base+(-p) := by
  simp [diff,Pulse.shift,probe,diameter]
  module

include hc in
theorem local_smooth (u : Space G Δ) (m i : Fin 2) :
    ContDiffAt ℝ ∞ (fun p => Dyad.row G Δ m u (Pulse.shift probe i p)) 0 := by
  have hx : Good (Pulse.shift probe i 0) := by rw [Pulse.shift_zero]; exact probe_small.1
  have hs := (state_smooth hc (Pulse.label m 2) hx).comp 0 (shift_smooth probe i).contDiffAt
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp 0 (contDiffAt_const.inner ℝ hs)

theorem first_match {u : Space G Δ} {c : ℝ}
    (h : ∀ x : Config 2 2, small x → flat x →
      profile u m x = 3 * sum x * radius (diff x)^(3-2*Δ) * c) :
    ∀ᶠ p in 𝓝 (0:Point 2), p 2 = 0 →
      Dyad.row G Δ m u (Pulse.shift probe 0 p) = ((3*c:ℝ):ℂ) * Ray.leaf (3-2*Δ) base p := by
  filter_upwards [(Dyad.shift_near probe 0).eventually probe_small.eventually] with p hp
  intro he
  change (profile u m (Pulse.shift probe 0 p):ℂ) = _ * ((p 0:ℂ) * Ray.radial _ _)
  rw [h _ hp (probe_flat _ _ he),first,probe_sum,Ray.radial]
  push_cast
  ring

theorem second_match {u : Space G Δ} {c : ℝ}
    (h : ∀ x : Config 2 2, small x → flat x →
      profile u m x = 3 * sum x * radius (diff x)^(3-2*Δ) * c) :
    ∀ᶠ p in 𝓝 (0:Point 2), p 2 = 0 →
      Dyad.row G Δ m u (Pulse.shift probe 1 p) = -(((3*c:ℝ):ℂ) * Ray.leaf (3-2*Δ) base (-p)) := by
  filter_upwards [(Dyad.shift_near probe 1).eventually probe_small.eventually] with p hp
  intro he
  change (profile u m (Pulse.shift probe 1 p):ℂ) = -(_ * (((-p) 0:ℂ) * Ray.radial _ _))
  rw [h _ hp (probe_flat _ _ he),second,probe_sum,Ray.radial,Pi.neg_apply]
  push_cast
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Witness
end
