module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Picture
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.State

/-! The true initial column and the reflected column are copies of
one mounted seed, with a common regular coordinate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Coupling

open Network Network.Flow
open Registration
open Registration.Arm (Anchor)
open Atlas (Cell)
open Mixed (Graph)
open Critical (Spacing)
open Letter.Period.Magnetic
open Footprint (realize SeedPair)
open Network.Flow.Slot (Mass Local)
open Mark (negative)
open Mark.Orbit (polarity push)
open scoped Classical Topology
open Filter

variable {κ : Type} {F F' : Frame κ} {M : Model F}
    {δ K u s C ε : ℝ} {ρ : Spacing} {n : ℕ} {v : Atlas.Space}

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

open Network.Eliminate (low)
open Calibration.High (Supply)

variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d : ℝ} {η : Wide} [FiniteDimensional ℝ (low Q Δ p)]
    {X : Supply κ Q Δ p d u η} {k : Atlas.Column.Kit X.F u Δ η}
    {c : Atlas.Column.Selected X k} {sp : Spectrum Q Δ}
    (j : SeedPair M sp c s) (g : Arm.Geometry M K) (he : K = 4*M.radius)
    (l : Patch.Mesh M K n) (i : Cell n)

local notation "W" => Carrier.Common (Mass X.F u)
local notation "E" => Mass X.F u
local notation "U" => low Q Δ p
local notation "i₀" => Orientation.choose i

def initial (δ : ℝ) : U →L[ℝ] W :=
  (orient i).comp (((j.ordinary δ).prod (j.picture g he l i₀ δ)).prod 0)

theorem initial_apply (x : U) :
    initial j g he l i δ x =
      ((j.ordinary δ x,Reflected.side i (j.picture g he l i₀ δ x)),0) := by
  change ((j.ordinary δ x,Reflected.side i (j.picture g he l i₀ δ x)),Reflected.side i 0) = _
  rw [map_zero]

theorem initial_total (x : U) :
    Carrier.total (initial j g he l i δ x) = Reflected.side i (j.picture g he l i₀ δ x) := by
  rw [initial_apply]
  exact add_zero _

theorem initial_mirror (x : U) :
    initial j g he l i.mirror δ x = Reflected.change Reflected.action (initial j g he l i δ x) := by
  rw [initial,initial,Orientation.choose_mirror,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply]
  apply (Reflected.change (Reflected.side i.mirror)).injective
  change Reflected.change (Reflected.side i.mirror) (Reflected.change (Reflected.side i.mirror) _) =
    Reflected.change (Reflected.side i.mirror)
      (Reflected.change Reflected.action (Reflected.change (Reflected.side i) _))
  rw [Reflected.direction_twice,Reflected.direction_mirror,Reflected.direction_twice]

theorem initial_mem (S : low Q Δ p →L[ℝ] Mass X.F u)
    (P : Finset (Cell n) → N Graph →L[ℝ] low Q Δ p)
    (x : U) (hx : j.Correct g he l i₀ δ x) :
    initial j g he l i δ x ∈ compatible M X.m.a δ η (l.pitch g) S P {i} := by
  let y : W := ((j.ordinary δ x,j.picture g he l i₀ δ x),0)
  have ht : Linked M X.m.a δ η (l.pitch g) i₀ y := ⟨seed j g he l x hx,map_zero _⟩
  have hy := from_linked S P (i := i) ht
  have hh : fromFace S P i y = initial j g he l i δ x := by
    rw [initial_apply]
    change ((j.ordinary δ x + S (P {i} (Reflected.side i 0)),
      Reflected.side i (j.picture g he l i₀ δ x)),Reflected.side i 0) = _
    rw [map_zero,map_zero,map_zero,add_zero]
  rwa [hh] at hy

theorem initial_spin (h : ∀ y : E, X.m.Q (push negative y) = Coordinate.spin sp p (X.m.Q y)) :
    ∀ᶠ δ in 𝓝 Δ, ∀ (n : ℕ) (l : Patch.Mesh M K n) (i : Cell n) (x : low Q Δ p),
      spin (initial j g he l i δ x) = initial j g he l i δ (Coordinate.spin sp p x) := by
  filter_upwards [j.ordinary_spin h,picture_sign (K := K) j h] with δ h₁ h₂ n l i x
  rw [initial_apply,initial_apply,spin_apply]
  simp only [← Reflected.side_neg,h₁,h₂,map_zero]

end Coupling

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
