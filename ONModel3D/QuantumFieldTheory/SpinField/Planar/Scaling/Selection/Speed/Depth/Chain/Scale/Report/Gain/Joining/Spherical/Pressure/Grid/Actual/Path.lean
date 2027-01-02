module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Actual.Sequence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Balance.Padded

/-! The measured path has now been assembled. Both signed chambers use
the true linearized operator of this same path. The padded count changes
only the normalization at the final mesh. -/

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

variable (h₀ : ∀ w : Flow.Family, w.1 = 0 → Mark.moment t.L w = 1)
    (hw : Last.price (χ.width (N-N)) z.ha B = z.W₀)
local notation "X₀" => q.slices χ N g₀ c
local notation "F₁" => q.edgeAt χ N g₀ c

namespace Config

def last : Balance.EndPoint (((X₀) N).pad z.pad) R C₁ L :=
  q.finish g₀ c ((a₁) N) ((h₁) N) h₀ hw

local notation "end₀" => q.last χ N g₀ c h₀ hw

def domain : Domain (fun i => Body (χ.width (N-i)) z.ha (W)) N R C₁ L :=
  Balance.Padded.domain (X₀) (F₁) z.pad (end₀)

def balanced : (q.domain χ N g₀ c h₀ hw).Balanced :=
  Balance.Padded.balanced (X₀) (F₁) z.pad (end₀)

def path : Tower (fun i => Body (χ.width (N-i)) z.ha (W)) N R C₁ L :=
  (q.balanced χ N g₀ c h₀ hw).tower

local notation "T₁" => q.path χ N g₀ c h₀ hw

theorem zero (i : Fin N) :
    (T₁).D i.val 0 = Chamber.transition χ N (q.sequence χ N g₀ c) i :=
  (Balance.Padded.zero (X₀) (F₁) z.pad (end₀) i.val i.isLt).trans (q.edge_zero χ N g₀ c i)

theorem sign (i : ℕ) : (T₁).sign i = Grid.Orbit.Sign.action (χ.width (N-i)) z.ha (σ₀) := rfl

theorem measured (i : ℕ) (x : Body (χ.width (N-i)) z.ha (W))
    (hx : x ∈ (q.level ((g₁) i) ((a₁) i) ((h₁) i)).states z.ha) :
    (T₁).Z i x = (board X z (χ.width_pos _) (ψ)).layer.Z x :=
  Balance.Padded.measured (X₀) (F₁) z.pad (end₀) i x hx

theorem count (i : ℕ) :
    (T₁).count i = χ.count (N-i) + Balance.Padded.extra N z.pad i := rfl

theorem reflection (i : ℕ) (x : Body (χ.width (N-i)) z.ha (W)) :
    (Grid.Orbit.spatial (χ.width (N-(i+1))) z.ha (E)).isometry ((T₁).T i x) =
      (T₁).T i ((Grid.Orbit.spatial (χ.width (N-i)) z.ha (E)).isometry x) :=
  Balance.Padded.reflected (X₀) (F₁) z.pad (end₀) i x

theorem tangent (i : ℕ) (x y : Body (χ.width (N-i)) z.ha (W)) :
    (Grid.Orbit.spatial (χ.width (N-(i+1))) z.ha (E)).isometry ((T₁).D i x y) =
      (T₁).D i ((Grid.Orbit.spatial (χ.width (N-i)) z.ha (E)).isometry x)
        ((Grid.Orbit.spatial (χ.width (N-i)) z.ha (E)).isometry y) :=
  Balance.Padded.reflected_derivative (X₀) (F₁) z.pad (end₀) i x y

end Config

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Actual
end
