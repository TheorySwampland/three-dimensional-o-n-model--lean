module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Tower.Coordinate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Chamber.Stage

/-! Transport the compatible subspace along the exact width equality
and certify the actual stage readout to the signed solver. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Coupling.Tower.Measurement

open Filter
open scoped Topology Classical Ring
open Network Network.Flow
open Network.Eliminate (low Label averaged)
open Network.Flow.Slot (Mass dimension)
open Calibration.High (Supply)
open Mark (negative)
open Mark.Orbit (push)
open Critical (Spacing)
open Critical.Interaction (UnitTwoPoint)
open Atlas (Cell)
open Registration
open Registration.Arm (Anchor)
open Letter.Period.Magnetic (N)
open Mixed (Graph)
open Equator.Rigid (normalizedKernel)

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u : ℝ} {η θ : Wide} [FiniteDimensional ℝ (low Q Δ p)]
    {X : Supply κ Q Δ p d u η} {sp : Spectrum Q Δ}
    {F : Frame κ} {M : Model F} {K : ℝ} {s : Spacing}
    {n m b : ℕ} {o : F.Tables} {l : Grade.Gain F o} {book : Mark.Book κ}
    {C A : ℝ} {t : Grade.Raw l book θ C A Δ} {v : Table.Map X.F.Tone}

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 180000

local notation "E" => Mass X.F u
local notation "U" => low Q Δ p
local notation "G" => N Graph
local notation "W" => Carrier.Common E
local notation "S" => sectionMap X sp
local notation "τ₀" => (X.m.a*X.F.ratio.val^3)
local notation "H" => Patch.sizeFee F book θ C M

variable (w : Measurement X sp M K s t v m b)

variable (m₀ : Patch.Mesh M K n)
    (a : Patch.Outlet M K (X.m.a*X.F.ratio.val^3) (Patch.sizeFee F book θ C M) s n)
    (i : Cell (n*b)) (y : Carrier.Common (Mass X.F u))

local notation "L" => w.link m₀
local notation "P" => lookup X (w.outlet m₀)
local notation "P′" => lookup X a

variable {r : ℕ} {c a₀ τ : ℝ} (p₀ : Projection.Tower.Path b r c a₀ τ)
    (last : Patch.Mesh M K (p₀.n (Fin.last r)))

def level (i : Fin (r+1)) :=
  w.space (w.mesh p₀ last i) (w.atLevel p₀ last i)

theorem cast_space {q : ℕ} (e : n = q) (m' : Patch.Mesh M K q) :
    (e ▸ w.space m₀ a : Finset (Cell q) → Submodule ℝ W) =
      w.space m' (castOutlet e a) := by
  subst q
  rfl

theorem level_before (j : Fin r) :
    (p₀.next j ▸ w.level p₀ last j.castSucc :
      Finset (Cell (p₀.n j.succ*b)) → Submodule ℝ W) =
      w.incoming (w.mesh p₀ last j.succ) := by
  unfold level
  rw [cast_space w _ _ (p₀.next j) (w.fine (w.mesh p₀ last j.succ)),current]
  rfl

open Pressure.Grid.Orbit (Step)

variable {a₁ : ℝ} {ha : 0 ≤ a₁} {k : ℕ} {c₀ D B p₁ δ R Z₀ H₀ L₀ C₁ : ℝ}
    (s₀ : Step M (Mass X.F u) (low Q Δ p) n b ha k c₀ D B p₁ δ R Z₀ H₀ L₀ C₁)

theorem certify {C₀ : ℝ} (hp : Patch.Prepared X M K H s m v C₀)
    (hr : ∀ i : Cell (n*b), s₀.m.read {i} = Coupling.read X)
    (he : s₀.m.empty = Coupling.empty M X.F u η (n*b))
    (ht : ∀ i, s₀.w.point i = w.forward m₀ a i) :
    Chamber.Recorded X v (m+1) (coefficient X S M K H s C₀) K s₀ :=
  Chamber.recorded s₀ L w.station a S w.small.1 w.small.2 w.right (abs_nonneg _)
    hp w.height hr he ht

end Coupling.Tower.Measurement

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
