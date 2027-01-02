module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Actual.Propagate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Orbit.Observed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Reading.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution.Raw.Normal

/-! Use one terminal graph table for both records. The value of each
physical exterior is preserved under the actual oriented point map. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Actual

open Finset Network Network.Flow
open Atlas (Cell)
open Spherical.Projection
open Registration (Model)
open Slot (Mass)
open Network.Eliminate (low)
open Calibration.High (Supply)
open Critical (Spacing)
open Mixed (Graph)
open Letter.Period.Magnetic (N)
open Grid.Orbit (Step allowance)
open scoped Classical Ring

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u : ℝ} {η θ : Wide} [FiniteDimensional ℝ (low Q Δ p)]
    {X : Supply κ Q Δ p d u η} {sp : Spectrum Q Δ}
    {F : Frame κ} {M : Model F} {K : ℝ} {s : Spacing}
    {n m b : ℕ} {o : F.Tables} {l : Grade.Gain F o} {book : Mark.Book κ}
    {C A : ℝ} {t : Grade.Raw l book θ C A Δ} {v : Table.Map X.F.Tone}
    {R C₁ L C₀ : ℝ}

set_option maxRecDepth 4096
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 180000

local notation "E" => Mass X.F u
local notation "U" => low Q Δ p
local notation "W" => Carrier.Common E
local notation "S" => Coupling.sectionMap X sp
local notation "τ₀" => (X.m.a*X.F.ratio.val^3)
local notation "H" => Registration.Patch.sizeFee F book θ C M
local notation "σ₀" => Coupling.spin (F' := X.F) (u := u)

namespace Config

variable {z : Plan M b R C₁ L} (q : Config X sp M K s t v m C₀ z)
    (g : Registration.Patch.Mesh M K n)
    (a : Registration.Patch.Outlet M K (X.m.a*X.F.ratio.val^3)
      (Registration.Patch.sizeFee F book θ C M) s n)
    (ha : Coupling.Natural (Coupling.sectionMap X sp) (Coupling.lookup X a))
    {r : ℝ} (φ : Convolution.Space M r →ₗ[ℝ] ℝ)

local notation "P₁" => Coupling.lookup X (q.w.outlet g)
local notation "P₀" => Coupling.lookup X a
local notation "T₀" => q.step g a φ

open Pressure.Convolution.Raw (Priced)
variable {m₀ : ℕ} {B : ℝ}
    (g₀ : Registration.Patch.Mesh M K m₀)
    (c : Priced t M (Cell.center (n := m₀)) (1/(m₀:ℝ)) univ B)
local notation "r₀" => (1/(m₀:ℝ))

def board (X : Supply κ Q Δ p d u η) (z : Plan M b R C₁ L)
    (hn : 0 < n) (φ : Convolution.Space M r →ₗ[ℝ] ℝ) :=
  Reading.record M r z.ha hn z.budget.charge.positive z.p z.D z.k
    (Grid.Orbit.Sign.action n z.ha (Coupling.spin (F' := X.F) (u := u))) φ

theorem commute (X : Supply κ Q Δ p d u η) (z : Plan M b R C₁ L)
    (hn : 0 < n) (φ : Convolution.Space M r →ₗ[ℝ] ℝ)
    (x : Body n z.ha (Carrier.Common (Mass X.F u))) :
    (board X z hn φ).sign ((Grid.Orbit.spatial n z.ha (Mass X.F u)).isometry x) =
      (Grid.Orbit.spatial n z.ha (Mass X.F u)).isometry ((board X z hn φ).sign x) :=
  (Grid.Orbit.spatial_commute
    (Coupling.spin (F' := X.F) (u := u)).toContinuousLinearEquiv.toContinuousLinearMap
    (Coupling.sign_reflect X.F u) x).symm

def slice := (q.level g a ha).slice (board X z g.pos φ) (commute X z g.pos φ)

include q g₀ in
theorem symm : Convolution.Symmetric M (r₀) c.table :=
  c.symmetric q.w.configured.ready.fit g₀.radius

def reading := Convolution.read M (r₀) c.table (q.symm g₀ c)

theorem unit (h₀ : ∀ w : Flow.Family, w.1 = 0 → Mark.moment t.L w = 1) :
    q.reading g₀ c 1 = 1 :=
  c.unit (q.symm g₀ c) q.w.configured.ready.fit h₀

include q g₀ in
theorem unchanged (x : N Graph) : N.eval _ (Polarity.neg x) c.table = N.eval _ x c.table := by
  obtain ⟨_,e,_,_,h₁,h₂⟩ := q.w.columns
  exact c.even sp e q.w.record.measured h₁ h₂ q.w.sign q.w.configured.ready.fit g₀.radius x

theorem observe (hm : m₀ ∣ n) :
    Grid.Orbit.Observed (q.step g a (q.reading g₀ c)) (q.before g)
      (q.level g a ha) (q.reading g₀ c) := by
  refine ⟨q.propagate g a ha _,z.budget.charge.room.ge,⟨c.table,fun _ => rfl⟩,
    fun _ => rfl,fun _ => rfl,?_⟩
  intro i y hy T O hO hT
  have hw : Reading.Window M m₀ n b :=
    ⟨g₀.pos,z.budget.charge.scale,q.w.configured.geometry.large,g₀.radius,hm⟩
  refine hw.measured c (q.symm g₀ c) g.pos hO (x := i) hT
    (Nat.mul_pos g.pos q.w.positive) _ _ ?_
  exact fun hu hr => q.w.external g a i y hu hr hy

end Config

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Actual
end
