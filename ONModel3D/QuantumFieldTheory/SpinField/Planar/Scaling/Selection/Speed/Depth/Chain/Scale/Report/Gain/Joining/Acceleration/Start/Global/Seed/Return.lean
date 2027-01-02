module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Seed.Column

/-! Pull both prices back to the same microscopic sample. Subtracting the pulled tests avoids any bound on the ratio to the unshrunk ordinary price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Seed

open Network Network.Flow
open Spherical Spherical.Projection
open Spherical.Projection.Registration
open Spherical.Projection.Registration.Arm (Anchor)
open Spherical.Atlas (Cell)
open Spherical.Mixed (Graph)
open Critical (Spacing)
open Letter.Period.Magnetic (N)
open Spherical.Projection.Footprint (realize SeedPair)
open Network.Flow.Slot (Mass Local)
open Mark (negative)
open Mark.Orbit (polarity push)
open Shield.Frontier.Letter
open Shield.Frontier.Letter.Activation.Record.Arc
open scoped Classical Topology
open Filter Finset

variable {κ : Type} {F : Frame κ} {M : Model F} {n : ℕ}
    {δ K u s : ℝ} {θ : Wide} (ht : M.loss ≤ θ.val)

set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

open Network.Eliminate (low)
open Calibration.High (Supply)

variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d : ℝ} {η : Wide} [FiniteDimensional ℝ (low Q Δ p)]
    {X : Supply κ Q Δ p d u η} {k : Atlas.Column.Kit X.F u Δ η}
    {c : Atlas.Column.Selected X k} {sp : Spectrum Q Δ}
    (j : SeedPair M sp c s) (g : Arm.Geometry M K) (he : K = 4*M.radius)
    (l : Patch.Mesh M K n) (i : Cell n)
    (hw : 32^3*θ.val ≤ j.θ.val)
local notation "U" => low Q Δ p
local notation "σ" => 1/(n:ℝ)

open Coupling
local notation "j₁" => widen ht j hw
local notation "g₁" => geometry ht g
local notation "l₁" => mesh ht l
local notation "i₀" => Orientation.choose i

theorem mounted_test (T : Table.Map Graph) :
    ∃ R : Table.Map (Local X.F u), ∀ y, N.eval _ (mounted j g he l i y) T = N.eval _ y R := by
  have e := j.mount g he l
  obtain ⟨R,hR⟩ := Footprint.send_test (u := u) (s := σ) (ρ := l.pitch g)
    (Anchor.cell i₀) e.price (sideTable i T)
  refine ⟨R,fun y => ?_⟩
  rw [← hR,side_eval]
  rfl

theorem returns (x : U) (L T : Table.Map Graph)
    (ha : ∀ w : Local X.F u, Plain w.val →
        N.eval _ ((model ht).raw (σ) (mountedGraph j g l i w)) L =
        N.eval _ (M.raw (σ) (mountedGraph j g l i w)) T) :
    N.eval _ (column ht j g he l i hw Δ x) L =
      N.eval _ (Spherical.Projection.Carrier.total (Coupling.initial j g he l i Δ x)) T := by
  obtain ⟨P,hP⟩ := mounted_test (j₁) (g₁) he (l₁) i L
  obtain ⟨U',hU⟩ := mounted_test j g he l i T
  have hm := (j.prepare.self_of_nhds.1 x)
  have hz : N.eval _ (j.sample Δ x) (P - U') = 0 := by
    refine (hm 0 (P - U') ?_).symm.trans (map_zero _)
    intro w h
    rw [map_zero,map_smul,_root_.smul_apply,smul_eq_mul,map_sub,
      ← hP,← hU,mounted_copy j g he l i w h]
    have hx := mounted_copy (j₁) (g₁) he (l₁) i w h
    change mounted (j₁) (g₁) he (l₁) i (Micro.copy j.C j.θ.val
      (Micro.small j.narrow.protect w j.scale.2 j.a j.narrow.small j.narrow.tuned h)) =
      (model ht).raw (σ) (mountedGraph j g l i w) at hx
    rw [hx,ha w h,sub_self,mul_zero]
  rw [map_sub,← hP,← hU,sub_eq_zero] at hz
  rw [Coupling.initial_total]
  exact hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Seed
end
