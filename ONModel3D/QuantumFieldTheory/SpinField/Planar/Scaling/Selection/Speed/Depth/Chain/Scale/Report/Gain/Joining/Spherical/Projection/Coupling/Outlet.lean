module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Natural
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Lookup
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Polarity.Base
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Polarity.Rod

/-! Equivariance of the singleton sheet and the zero terminal
sheet. Each moving coordinate uses the causal scan of the actual support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Coupling

open Network Network.Flow
open Registration
open Atlas (Cell)
open Mixed (Graph)
open Letter.Period.Magnetic (N)
open Network.Flow.Slot (Mass)
open Network.Eliminate (low)
open Calibration.High (Supply)
open Critical (Spacing)
open Mark (negative)
open Mark.Orbit (push)
open scoped Classical

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u : ℝ} {η : Wide} [FiniteDimensional ℝ (low Q Δ p)]
    {F : Frame κ} {M : Model F} {K τ H : ℝ} {s : Spacing} {n b m : ℕ}
    (X : Supply κ Q Δ p d u η)

local notation "W" => Carrier.Common (Mass X.F u)
local notation "U" => low Q Δ p
local notation "E" => Mass X.F u

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

open Registration.Arm (Anchor)
open Network.Eliminate (Label averaged)
open Equator.Rigid (normalizedKernel)

variable (sp : Spectrum Q Δ)

theorem lookup_natural (a : Patch.Outlet M K τ H s n)
    (ha : ∀ i y, Stream.coordinate X.m (a.read i (Polarity.neg y)) =
      Coordinate.spin sp p (Stream.coordinate X.m (a.read i y))) :
    Natural (sectionMap X sp) (lookup X a) := by
  refine ⟨lookup_mirror X a,fun T z => ?_⟩
  by_cases h : ∃ i, T = {i}
  · obtain ⟨i,rfl⟩ := h
    rw [lookup_single,lookup_single,Reflected.side_neg,ha,section_spin]
  rw [lookup,dite_eq_right h]
  simp only [_root_.zero_apply,map_zero]

theorem terminal_natural (hτ : 0 < τ) (hH : 0 ≤ H) :
    Natural (sectionMap X sp) (lookup X (Patch.terminal M K τ H s n hτ hH)) := by
  refine lookup_natural X sp _ fun _ _ => ?_
  simp only [Patch.terminal,_root_.zero_apply,map_zero]

variable {p₀ : ℝ} (e : OrthonormalBasis κ ℝ (low Q Δ p₀))
    {book : Mark.Book κ} {J : Mark.Space ℝ →ₗ[ℝ] ℝ}
    {c : κ → Label book.lo book.hi →₀ ℝ} {c' : κ → Mobius.Table.Outside →₀ ℝ}
    (he : X.F.ends = book.ends)
    (hc : book.left = averaged sp.system sp.orthogonal e c)
    (hr : book.right = averaged sp.system sp.orthogonal e c')
    (hJ : Mark.Agrees J (normalizedKernel Q) Δ) (hs : Mark.Similar J)
    (hi : Mark.Orbit.Invariant book ℝ) (hg : Mark.Keeps J negative)
    (hF : F.ends = book.ends)
    {L : Mark.Space ℝ →ₗ[ℝ] ℝ} {D : Module.End ℝ (κ → ℝ)}
    (hk : Mark.Keeps L negative) (hD : ∀ y, Mark.gram F L (D y) = y)
    (h : Patch.Link M K τ s n b m)
    (q : ∀ x : Cell (n*b), Patch.Station M Cell.center x H)
    (hq : ∀ i, (q i).read = fun g => g.value (Anchor.cell i).pole book L D F)

include he hc hr hJ hs hi hg hF hk hD hq in
theorem outlet_natural {δ : ℝ} (hδ : 0 ≤ δ) (hd : δ ≤ 2) :
    Natural (sectionMap X sp) (lookup X (h.outlet q hδ hd)) := by
  refine lookup_natural X sp _ fun i y => ?_
  exact Polarity.base X sp e he hc hr hJ hs hi hg _ _
    (Polarity.scan sp e hF hc hr hk hD h i (q i) δ (fun g => congrFun (hq i) g) y)
    (h.causal i (q i) δ y)

end Coupling

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
