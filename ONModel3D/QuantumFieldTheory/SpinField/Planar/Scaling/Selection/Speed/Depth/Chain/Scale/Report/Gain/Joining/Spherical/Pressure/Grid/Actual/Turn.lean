module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Actual.Flux
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard.Mirror

/-! Reflection intertwines every actual tangent of the magnetic array.
The initial measure uses the same cap window on both sides. -/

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
local notation "W" => Spherical.Projection.Carrier.Common E
local notation "S" => Coupling.sectionMap X sp
local notation "τ₀" => (X.m.a*X.F.ratio.val^3)
local notation "H" => Registration.Patch.sizeFee F book θ C M
local notation "σ₀" => Coupling.spin (F' := X.F) (u := u)

open Spherical.Projection.Registration
open Coupling.Tower.Measurement (castOutlet)

variable (χ : Atlas.Resolution) (N : ℕ)
    {z : Plan M χ.b R C₁ L} (q : Config X sp M K s t v m C₀ z)
    (g₀ : Registration.Patch.Mesh M K (χ.width (N-N)))

local notation "Y₀" => χ.width (N-N)
local notation "F₀" => Spherical.Projection.Tower.Path.full χ N (le_refl 4)
local notation "σ" => (1/((χ.width (N-N)):ℝ))

open Pressure.Convolution.Raw (Priced)
variable {B : ℝ}
    (c : Priced t M (Cell.center (n := χ.width (N-N))) (1/((χ.width (N-N)):ℝ)) univ B)
local notation "ψ" => q.reading g₀ c
local notation "g₁" => q.mesh χ N g₀
local notation "a₁" => q.gate χ N g₀
local notation "h₁" => q.natural χ N g₀

variable (h₀ : ∀ w : Flow.Family, w.1 = 0 → Mark.moment t.L w = 1)
    (hw : Last.price (χ.width (N-N)) z.ha B = z.W₀)
local notation "X₀" => q.slices χ N g₀ c
local notation "F₁" => q.edgeAt χ N g₀ c

namespace Config

variable {D P ξ ε : ℝ} {f : SpinTest 2} (h : q.Charge D P ξ)
local notation "T₁" => q.path χ N g₀ c h₀ hw
local notation "χ₀" => Hard.partition χ N
local notation "u₀" => q.origin ((g₁) 0) ((a₁) 0) h χ₀
local notation "cost₁" => (Real.exp (4*z.k:ℝ)*P)

local notation "Φ" => q.flux χ N g₀ c h₀ hw h


open Letter.Packet.Field.Plane (mirrorTest)
open Grid.Orbit (spatial spatial_put mirror_singleton)
local notation "turn" => Reflected.change Reflected.action
local notation "P₀" => Coupling.lookup X ((a₁) 0)
local notation "packet₀" => q.instant ((g₁) 0) ((a₁) 0) h (χ₀)

theorem flip_instant (f : SpinTest 2) (j : Cell (χ.width N)) :
    (turn) ((packet₀) f j) = (packet₀) (mirrorTest f) j.mirror := by
  change (turn) (enter (S) (P₀) {j} (((χ₀).part j).packet _ f)) =
    enter (S) (P₀) {j.mirror} (((χ₀).part j.mirror).packet _ (mirrorTest f))
  rw [enter_turn (S) (P₀) ((h₁) 0),Hard.flip_packet,mirror_singleton]

theorem flip_origin (f : SpinTest 2) :
    (spatial (χ.width N) z.ha (E)).isometry ((u₀) f) = (u₀) (mirrorTest f) := by
  rw [origin_apply,origin_apply,map_smul,Hard.fill_apply,Hard.fill_apply,map_sum]
  refine congrArg (fun x => Real.exp (4*z.k:ℝ) • x) (Fintype.sum_equiv
    (⟨Cell.mirror,Cell.mirror,Cell.mirror_mirror,Cell.mirror_mirror⟩ :
      Cell (χ.width N) ≃ Cell (χ.width N)) _ _ fun j => ?_)
  rw [spatial_put ((canvas (χ.width N) z.ha).point j),mirror_singleton,
    q.flip_instant χ N g₀ h]
  rfl

theorem flip_flux (f : SpinTest 2) (i : ℕ) :
    (spatial (χ.width (N-i)) z.ha (E)).isometry ((Φ) i f) = (Φ) i (mirrorTest f) := by
  induction i with
  | zero => exact q.flip_origin χ N g₀ h f
  | succ i ih =>
    rw [flux_next,flux_next,q.tangent χ N g₀ c h₀ hw,map_zero,ih]

end Config

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Actual
end
