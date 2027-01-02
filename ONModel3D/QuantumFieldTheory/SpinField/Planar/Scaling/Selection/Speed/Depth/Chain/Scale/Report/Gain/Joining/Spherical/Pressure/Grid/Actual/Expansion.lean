module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Actual.Jet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Actual.Path
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Letter.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Letter.Initial

/-! One family of measured graph components for the physical starting
product, using only the unspecialized raw law and this terminal mesh. -/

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

open Atlas.Column (Index)
open Equator.Rigid (normalizedLaw)

variable {μ : ℝ} {kit : Atlas.Column.Kit X.F u Δ η}
    {i₀ : Atlas.Column.Selected X kit} (j : Footprint.SeedPair M sp i₀ μ)
    {W₀ δ : ℝ}

local notation "Y" => Cell (χ.width N)
local notation "F₃" => (Cell (χ.width N) → low Q Δ p)
local notation "seed" => Coupling.start j q.w.configured.geometry q.w.configured.size
  ((g₁) 0) t.δ z.ha
local notation "O₀" => i₀.instrument χ sp.system.normalized
local notation "L₁" => Coupling.Letter.read j z.k χ N

namespace Config

structure Expansion (W₀ δ : ℝ) where
  piece : Finset Y → F₃ → Letter.Period.Magnetic.N Graph
  split : Entry.Split z.ha (Coordinate.spin sp p) M (χ.width_pos N) σ R piece
  small : Entry.Small z.ha (Entry.residual piece z.ha χ.b z.p z.k seed) W₀ δ R
  reverse : ∀ x : F₃, ‖x‖ ≤ R+R →
    ∑ i ∈ univ.powerset, (ψ) (Convolution.lift M (Reading.step_pos (χ.width_pos N)) σ
      (piece i x)) = ((O₀).grid N).polynomial (normalizedLaw Q) ((L₁) x)

variable (d₀ : q.Expansion χ N g₀ c j W₀ δ)
    (hv : Coupling.Visible j q.w.configured.geometry q.w.configured.size t.δ)

def initial := q.input j ((g₁) 0) d₀.piece ((a₁) 0)

def first := q.slope j ((g₁) 0) d₀.piece ((a₁) 0) d₀.small

local notation "U₀" => q.initial χ N g₀ c j d₀

include hv

theorem initial_mem (x : F₃) :
    (U₀) x ∈ (q.level ((g₁) 0) ((a₁) 0) ((h₁) 0)).states z.ha :=
  q.input_mem j _ _ _ ((h₁) 0) hv d₀.split x

theorem reverse (x : F₃) (hx : ‖x‖ ≤ R+R) :
    (board X z (χ.width_pos _) (ψ)).layer.Z ((U₀) x) =
      ((O₀).grid N).polynomial (normalizedLaw Q) ((L₁) x) :=
  (q.input_sum j ((g₁) 0) d₀.piece ((a₁) 0) hv d₀.split (ψ) x hx).trans (d₀.reverse x hx)

end Config

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Actual
end
