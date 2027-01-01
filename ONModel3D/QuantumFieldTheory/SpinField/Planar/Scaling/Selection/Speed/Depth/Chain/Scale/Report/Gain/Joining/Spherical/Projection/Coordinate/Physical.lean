module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Orbit.State
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coordinate.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coordinate.Sign
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Base

/-! The vacuum and common reversal on the local graph space
use the same base table and compensation as the renewal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

open Critical Network Network.Flow
open Network.Flow.Slot (Mass)
open Network.Eliminate (low)
open Calibration.High (Supply)
open QFTInfra.Foundation (Point)
open Letter.Period.Magnetic Letter.Period.Magnetic.Initial
open Network.Flow.Slot (Local Line point)
open Calibration.High
open scoped Ring

namespace Coordinate

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u : ℝ} {η : Wide} [FiniteDimensional ℝ (low Q Δ p)]
    (X : Supply κ Q Δ p d u η)

local notation "E" => Mass X.F u
local notation "U" => low Q Δ p
local notation "B" => X.F.ratio.val
local notation "W" => Table.Map X.F.Tone

open Mark (negative)
open Mark.Orbit (push polarity)
open Letter.Period.Magnetic.Report (vacuum)

theorem normalized (s : Spectrum Q Δ) :
    mass X X.base (vacuum X.F u η) = 1 := by
  let w : Local X.F u :=
    ⟨Letter.Period.Magnetic.Placement.empty,Letter.Period.Magnetic.Placement.valid_empty X.F u⟩
  have he : count w.val.2 = 0 := by
    have : IsEmpty (Fin w.val.1) := inferInstanceAs (IsEmpty (Fin 0))
    rw [count,Finset.sum_of_isEmpty]
  have ha : atom X.m.a η w = vacuum X.F u η := by
    rw [atom,he,pow_zero,one_smul]
    rfl
  rw [← ha,read_atom]
  exact Flow.reference_empty s.value_one (show w.val.1 = 0 from rfl)

def Even : Prop :=
  ∀ w : Local X.F u, polarity negative w.val *
    Flow.reference (Equator.Rigid.normalizedKernel Q) Δ X.k X.F.protect B w.val =
    Flow.reference (Equator.Rigid.normalizedKernel Q) Δ X.k X.F.protect B w.val

theorem even {b : Mark.Book κ} {J : Mark.Space ℝ →ₗ[ℝ] ℝ}
    {D : Module.End ℝ (κ → ℝ)} (he : X.F.ends = b.ends)
    (hd : ∀ y, Mark.gram X.F J (D y) = y) (hs : Mark.Similar J)
    (hi : Mark.Orbit.Invariant b ℝ) (hg : Mark.Keeps J negative)
    (h : b.Printed J D X.F
      (Flow.reference (Equator.Rigid.normalizedKernel Q) Δ X.k X.F.protect B)) :
    Even X := by
  intro w
  have hv : Mark.Orbit.permute negative w.val = w.val := congrArg Subtype.val (turn_neg w)
  have hw := Mark.Book.sign_state X.h.fit w.property he hd hs hi hg
  have hr := hg (b.state J D X.F w.val)
  rw [hw,hv,map_smul,smul_eq_mul] at hr
  rw [b.state_eq J D h w.property.1 w.property.2.1]
  exact hr

theorem reversal (h : Even X) (x : E) : mass X X.base (push negative x) = mass X X.base x := by
  refine congrFun (atomic X (signed X (tested_mass X X.base)) (tested_mass X X.base) ?_) x
  intro w
  rw [atomic_sign,map_smul,smul_eq_mul,read_atom]
  exact h w

def graph (s : Spectrum Q Δ) (h : Even X) : Signed.Data E :=
  ⟨push negative,mass X X.base,vacuum X.F u η,vacuum_fixed,normalized X s,twice,reversal X h⟩

end Coordinate

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
