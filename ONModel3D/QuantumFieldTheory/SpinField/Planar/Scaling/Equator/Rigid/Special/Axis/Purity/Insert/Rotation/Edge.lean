module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Rotation.Disc
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Rotation.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Actual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Actual
import Mathlib.Tactic.Linarith

/-! Bounds for the two slit orders on the transverse part of the
cylinder. The translated disk is used on the far side of the stress. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Rotation

open Critical Filter MeasureTheory NonGaussian Metric
open Equator.Loop.Time.Light.Plane (nested_le localNet Hilbert)
open Planar.Recovery.Plane (Realization)
open Planar.Recovery.Plane.Cone.Physical (translation)
open Thermal.Dose.Transport.Physical (disc)
open Thermal.Dose.Transport.Physical.Mesh (Surface)
open UniqueCFT.Entropy.Pulse (planeNet planeNet_open)
open UniqueCFT.Geometry.Pulse (develop position shadow)
open Radial (travel space_move develop_norm position_place time_place)
open scoped Topology InnerProductSpace

attribute [-instance] WithCStarModule.instCStarModuleComplex

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)} {t : ℕ → ℝ} {g : Grid hν U t}
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → SpinConfiguration 2} {Y : Ξ → Field 2}
    (c : Realization ρ ν.toMeasure g.Q π Y (fun i => Planar.Recovery.Strong.Mesh.field g.F (probeUnit ν g.F g.p) (g.a i)))
    (hn : g.Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (d : Surface c hν g.raw g.vanishing g.limit hn g.large hW g.speed g.scale)

local notation "N" => localNet hν (nested_le U hW) g.tends
local notation "R" => travel (translation hν hW g.tends)

open Equator.Loop.Time.Light.Plane (origin origin_norm time_origin)
open Thermal.Dose.Transport.Physical (heat_time)
open UniqueCFT.Entropy.Pressure (heat)
open Radial (plane_commute plane_symm)

local notation "H" => Hilbert hν (nested_le U hW) g.tends
local notation "Ω" => origin hν (nested_le U hW) g.tends
local notation "κ" => (fun a : ℝ => Equator.Loop.Time.Light.Plane.time hν (nested_le U hW)
  g.tends ((a:ℂ)*Complex.I))
local notation "p" => heat d.space.clock

set_option maxHeartbeats 1300000 in
theorem edge (X : Column g) (i j : Fin 3) {s b a : ℝ} (hs : 0 < s)
    (he : s = 3*b) (_ha : 0 < a) (ha' : 40*a < s/100) :
    ∃ C > (0:ℝ), ∀ A ∈ N (disc a), ∀ τ : ℝ, 0 < τ → τ ≤ s/40 →
    ∀ z : ℂ, 4*s ≤ ‖z‖ → ∀ x : H,
      ‖⟪R (0,-z) (A Ω),cellValue hW X i j τ (s-τ-b) (R (0,-z) x)⟫_ℂ‖ ≤ C*‖A‖*‖x‖ ∧
      ‖⟪R (0,-z) Ω,cellValue hW X i j b τ (R (0,-z) (A.adjoint (p (s-b) x)))⟫_ℂ‖ ≤ C*‖A‖*‖x‖ := by
  obtain ⟨C,hC,h⟩ := separated hW X i j (show 0 < s/4 by linarith only [hs])
  refine ⟨C,hC,fun A hA τ hτ hτ' z hz x => ?_⟩
  let T := R (0,-z)
  let Y := T.conjStarAlgEquiv A
  have hm : Y ∈ N (ball (-z) a) := move_disk c hn hW d hA z
  have hm' : Y.adjoint ∈ N (ball (-z) a) := star_mem hm
  have hb : 0 < b := by linarith only [hs,he]
  have hb' : s/4 ≤ b := by linarith only [hs,he]
  have hj : s/4 ≤ s-τ-b := by linarith only [hs,he,hτ']
  have hk : s/4 ≤ s-b := by linarith only [hs,he]
  have hd := distant hs ha' hz
  have hcost := h _ isOpen_ball isBounded_ball hd _ hm'
  rw [ContinuousLinearMap.adjoint.norm_map,show ‖Y‖ = ‖A‖ from StarAlgEquiv.norm_map T.conjStarAlgEquiv A] at hcost
  have hY (w : H) : T (A w) = Y (T w) := by
    change _ = T.conjStarAlgEquiv A _
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,LinearIsometryEquiv.symm_apply_apply]
  have hY' (w : H) : T (A.adjoint w) = Y.adjoint (T w) := by
    change T (star A w) = star (T.conjStarAlgEquiv A) (T w)
    rw [← map_star,LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,LinearIsometryEquiv.symm_apply_apply]
  have hv : κ b (T Ω) = T Ω := by
    rw [show κ b (T Ω) = T (κ b Ω) from plane_commute hν hW g.tends _ hb.le _ _,
      time_origin hν _ _ (by simpa using hb.le)]
  have hbnd (Z : H →L[ℂ] H) (hZ : ‖Z‖ ≤ C*‖A‖) :
      ‖⟪T Ω,Z (T x)⟫_ℂ‖ ≤ C*‖A‖*‖x‖ := by
    refine (norm_inner_le_norm _ _).trans ?_
    rw [T.norm_map,origin_norm,one_mul,← T.norm_map x]
    exact Z.le_of_opNorm_le hZ _
  constructor
  · rw [hY,← ContinuousLinearMap.adjoint_inner_right]
    have hh := hbnd _ (hcost b hb' (s-τ-b) hj τ hτ).1
    change ‖⟪T Ω,κ b (Y.adjoint (cellValue hW X i j τ (s-τ-b) (T x)))⟫_ℂ‖ ≤ _ at hh
    rw [← plane_symm hν hW g.tends _ hb,hv] at hh
    exact hh
  · have hsb : 0 ≤ s-b := by linarith only [hs,he]
    rw [hY',heat_time hν g.raw g.vanishing g.limit hn g.large hW g.speed g.scale d.space hsb,
      show T (κ (s-b) x) = κ (s-b) (T x) from (plane_commute hν hW g.tends _ hsb _ _).symm]
    have hh := hbnd (cellValue hW X i j b τ * Y.adjoint * κ (s-b)) (hcost b hb' (s-b) hk τ hτ).2
    change ‖⟪T Ω,cellValue hW X i j b τ (Y.adjoint (κ (s-b) (T x)))⟫_ℂ‖ ≤ _ at hh
    exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Rotation
end
