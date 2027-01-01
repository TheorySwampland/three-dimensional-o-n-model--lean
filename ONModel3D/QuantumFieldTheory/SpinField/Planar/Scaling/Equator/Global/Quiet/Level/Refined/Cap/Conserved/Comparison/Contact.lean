module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Comparison.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Collision.Cut
import Mathlib.Tactic.Linarith

/-! Take the two weak divergences before the width limit. The angular
identity is evaluated at the true energy of the passive primary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Comparison

open Critical Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction (Kernel)
open Stress (magneticExtension wardPartial wardPartial_apply)
open Stress.Insertion.Radial (Space Eigen Band Lowest BoundedOrbit flow)
open Stress.Multiple.Expansion.Window
open Stress.Visible.Spin (Family)
open scoped Topology InnerProductSpace

variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]
    {K : Kernel 2} {μ : FieldLaw 2} {Δ p d : ℝ}
    {A : Table ι} {B : Table κ} {C : Table τ} {r : Spacing}
    {x y : Point 2}
local notation "G₀" => magneticExtension K
variable {u v : Space (magneticExtension K) Δ}

open Stress.Insertion.Radial (Primary angularVelocity magnify)
open Stress.Insertion.Radial.Mirror (values active_entry evaluate_eq)
open Stress.WardFlux.Single (LocalLaw localCharge current)
open Stress.Collision (turn turn_skew)
open Stress.Multiple.Expansion.Window.Table (ringRegion sources finite)
open StressTensor.IsingIII.WardCharge (action)
variable {i j : Fin 3} {g : RealTest}
    {U : Family (Primary (magneticExtension K) Δ 3)}
local notation "physicalKernel" => Stress.Insertion.Radial.Mirror.active G₀ Δ (values U)

open Stress.Insertion.Radial.Mirror (RigidZero weak_of_covariance)
open Stress.Collision (annular_of_weak rotation_limit exists_cut)
open Stress.Visible.Spin (Covariant)
open Stress.Insertion.Radial (angles)

theorem contact (hl : MagneticLaw μ K Δ)
    (hu : Covariant (angles hl.conformal hl.orbit 3) U)
    (hU : LocalLaw physicalKernel K Δ)
    (hd : 3 ≤ d) (hp : 2*d+3 < p) (hf : FiniteDimensional ℝ (Band G₀ Δ p))
    (V : Family (Space G₀ Δ)) (hs : ∀ i j, V i j = V j i)
    (he : ∀ i j, Eigen G₀ Δ d (V i j)) (hv : v ∈ Primary G₀ Δ d)
    (hz : RigidZero G₀ Δ V) (hij : i ≠ j) :
    ⟪v,angularVelocity G₀ Δ i j (V 0 0)⟫_ℝ = 0 := by
  obtain ⟨_,_,T,hT,ha⟩ := symmetric hl.conformal hf (values U)
    (fun a b => congrArg Subtype.val (hu.symmetric a b)) (fun a b => (U a b).property.1)
  obtain ⟨_,_,H,hH,hb⟩ := symmetric hl.conformal hf V hs he
  obtain ⟨_,C,hc⟩ := packet hl.conformal hf (Stress.Insertion.Radial.primary_mem.mp hv).1
  obtain ⟨g,hg,hcut,hne,hfa⟩ := exists_cut
  have hv' := (Stress.Insertion.Radial.primary_mem.mp hv).2
  let P := diagram K Δ d T H v
  have ht := testable hl (fun a b => (ha a b).valid) (fun a b => (hb a b).valid) d v
  have h₁ (r : Spacing) (a b c e : Fin 3) : P r a b c e = P r b a c e := by
    unfold P diagram
    rw [hT a b]
  have h₂ (r : Spacing) (a b c e : Fin 3) : P r a b c e = P r a b e c := by
    unfold P diagram
    rw [hH c e]
  have hh := annular_of_weak ht h₁ h₂
    (left_weak hl hd hp ha (fun a b => (hb a b).valid) hc
      (weak_of_covariance hl.conformal hl.orbit hu))
    (right_weak hl hd hp (fun a b => (ha a b).valid) hb hc hv' hz.weak)
    hcut (passive_torque hl hd hp (fun a b => (ha a b).valid) hb hc hv' hz g hg hcut)
  exact tendsto_nhds_unique (rotation_limit ht hcut
    (active_torque hl hU hd hp ha (H := H) (hb 0 0) hc hg hcut hne hfa hij))
    (hh.active (turn_skew i j) 0 0)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Comparison
end
