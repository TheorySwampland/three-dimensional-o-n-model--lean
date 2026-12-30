module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Exhaust.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Reach
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Orbit

/-! Approximate a real magnetic multiplier away from a fixed ball.
The approximants commute with the ball algebra and are uniformly
bounded, so cyclicity upgrades convergence on the vacuum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Diagonal

open Critical Filter MeasureTheory
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane.Bridge (Config)
open Equator.Contact.Outer.Multiply
open Length (Band)
open Planar.Recovery.Plane (space vacuum)
open Planar.Recovery.Plane.Hole (Reading)
open UniqueCFT.Entropy
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ]

open Selection.Letter.Packet.Field.Plane (zeroRecord zeroRecord_le)
open Planar.Recovery.Plane.Embedding (realVector)
open Recovery.Separation.Transfer (Square)
open Recovery.Strong
open StatisticalMechanics.PhaseDiagram
open Planar.Recovery.Plane

open Set
open Equator.Contact.Outer (sites)
open Light.Recover (pullback)
open Light.Plane (nested nested_le)
open Magnetic (op op_self)
open Planar.Recovery.Plane.Contact (planePosition)
open Planar.Recovery.Plane.Arm.Diagonal (net generators mem_net)


variable {ρ : Measure Ξ} [IsProbabilityMeasure ρ] {β : ℕ → Band}
    {μ : FieldLaw 2} {π : ℕ → Ξ → Config} {G : Ξ → Field 2}
    {S : LatticeFamily} {z a : ℕ → Spacing}
    (r : Surface.Realization ρ β μ π G (fun n => Mesh.field S (fun _ => z n) (a n)))
    (hS : IsRawField S) (hβ : Reheat.Realization S β a z μ)
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)

local notation "V" => nested U W
local notation "v₀" => nested_le U hW
local notation "τ" => ht.mono_left hu
local notation "P" => realize β v₀ τ
local notation "N" => localNet β v₀ τ
local notation "H" => Hilbert β v₀ τ
local notation "Ω" => origin β v₀ τ

variable {J : space μ →ₗᵢ[ℂ] Hilbert β (nested_le U hW) (ht.mono_left hu)}
    (l : Link ρ β μ π G (nested_le U hW) (ht.mono_left hu) J)
    (hg₀ : Generation t (realize β (nested_le U hW) (ht.mono_left hu))) (hi : Opening.Expands r)

local notation "D₀" => net P N J

open Planar.Recovery.Plane.Arm.Diagonal (distance)
open Metric

set_option maxHeartbeats 1200000 in
include r hS hβ he l hg₀ hi in
theorem exterior {Y : Set ℂ} (hY : IsOpen Y) (hy : Y.Nonempty) {b : ℕ → Reading}
    (hstay : ∀ᶠ i in U, ∀ k ∈ (b i).s, planePosition (a i) k.1 ∉ Y)
    {f : Field 2 → ℝ} (hf : Measurable[zeroRecord] f) (bf : ∀ φ, |f φ| ≤ 1)
    (hlim : Tendsto (fun i => ∫ ξ, ((b i).value (π i ξ) - f (G ξ))^2 ∂ρ) U (𝓝 0)) :
    Reduces P D₀ (op V b) := by
  obtain ⟨z,hz⟩ := hy
  obtain ⟨d,hd,hsub⟩ := nhds_basis_closedBall.mem_iff.mp (hY.mem_nhds hz)
  let C := ball z d
  have hc := l.ambient.cyclic C isOpen_ball (nonempty_ball.mpr hd)
  have haway : ∀ᶠ i in U, ∀ k ∈ (b i).s, planePosition (a i) k.1 ∉ C :=
    hstay.mono fun i hi k hk hin => hi k hk (hsub (ball_subset_closedBall hin))
  have hr := remote hu hW ht he l isOpen_ball isBounded_ball haway
  have hj := l.j_vacuum
  have hs := action_along r hS hβ hu l b f hf bf hlim (Planar.Recovery.Plane.vacuum μ)
  rw [hj] at hs
  have hcy : Dense {y : H | ∃ A ∈ N C, y = A Ω} := by
    intro y
    refine closure_mono ?_ (hc y)
    rintro _ ⟨A,rfl⟩
    exact ⟨A.val,A.property,rfl⟩
  refine Reduces.of_vacuum hcy (op_self V b) hr ?_ hs ?_
  · rw [← Magnetic.op_multiply]
    apply remote hu hW ht he l isOpen_ball isBounded_ball
    filter_upwards [haway] with i hi k hk
    exact hi k (by simpa only [Magnetic.multiply,Finset.union_self] using hk)
  refine Planar.Recovery.Plane.Arm.Orbit.mem_of_approximation (C := 1) hc hr ?_
  intro ε hε
  obtain ⟨D,g,c,hD,_,_,hg,bg,hdist,hfit,hg'⟩ :=
    Exhaust.exterior r hS hβ hu hi he
      hY (isCompact_closedBall _ _) hsub hf bf hε b hstay hlim
  obtain ⟨hmem,hact⟩ := lift r hS hβ hu hW ht l hg₀ hD
    (fun i k hk => (hfit i k hk).1) hg bg hg'
  have hremote := remote hu hW ht he l (Y := C) isOpen_ball isBounded_ball (b := c)
    (.of_forall fun i k hk h => (hfit i k hk).2 (ball_subset_closedBall h))
  refine ⟨_,hmem,hremote,norm_le (β := β) hu hW ht c,?_⟩
  have hvec := hact (Planar.Recovery.Plane.vacuum μ)
  rw [hj] at hvec
  rw [pullback_vector hs,hvec,← dist_eq_norm,(J).isometry.dist_eq]
  exact lt_of_eq_of_lt (Planar.Recovery.Plane.Arm.Diagonal.distance μ hf bf hg bg) hdist

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Diagonal
end
