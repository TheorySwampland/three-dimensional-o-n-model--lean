module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Actual.Path
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Static.Plan
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Actual.Channel.Neutral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Actual.Channel.Magnetic

/-! Build the neutral and magnetic lifts from the same physical steps at depth N. -/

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
open scoped Classical Ring Spherical.Projection.Chamber

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u : ℝ} {η θ : Wide} [FiniteDimensional ℝ (low Q Δ p)]
    {X : Supply κ Q Δ p d u η} {sp : Spectrum Q Δ}
    {F : Frame κ} {M : Model F} {K : ℝ} {s : Spacing}
    {n m b : ℕ} {o : F.Tables} {l : Grade.Gain F o} {book : Mark.Book κ}
    {C A : ℝ} {t : Grade.Raw l book θ C A Δ} {v : Table.Map X.F.Tone}
    {R C₁ L C₀ : ℝ}

set_option maxRecDepth 6144
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 240000

local notation "E" => Mass X.F u
local notation "U" => low Q Δ p
local notation "W" => Carrier.Common E
local notation "S" => Coupling.sectionMap X sp
local notation "τ₀" => (X.m.a*X.F.ratio.val^3)
local notation "H" => Registration.Patch.sizeFee F book θ C M
local notation "σ₀" => Coupling.spin (F' := X.F) (u := u)

open Spherical.Projection.Registration
open Coupling.Tower.Measurement (castOutlet)


open Pressure.Convolution.Raw (Priced)
open Atlas.Column (Index)
open Spherical.Projection.Tower (Cost)
open Chamber (Stride Prepared)
open Pressure.Route (Reflection)
open Reference.Intermediate (stop)
open Spherical.Projection.Registration

variable {k : ℕ} {D p₀ δ σ B μ₀ γ ξ e τ : ℝ}
    (z : Coupling.Static.Common M b k n (reserve M X) D p₀ δ d σ B)
    (q : Config X sp M K s t v m C₀ z.plan)
    (N : ℕ) (g₀ : Patch.Mesh M K (z.resolution.width (N-N)))
    (c : Priced t M (Cell.center (n := z.resolution.width (N-N)))
      (1/((z.resolution.width (N-N)):ℝ)) univ B)
    (h₀ : ∀ w : Flow.Family, w.1 = 0 → Mark.moment t.L w = 1)
    (hw : Last.price (z.resolution.width (N-N)) z.plan.ha B = z.plan.W₀)
    {kit : Atlas.Column.Kit X.F u Δ η} {sel : Atlas.Column.Selected X kit}
    (j : Footprint.SeedPair M sp sel μ₀) (hp : 0 ≤ p)
    {r : Cost (1+Chamber.reserve X sp hp j q.ev)}
    (mesh : Patch.Mesh M K (z.resolution.width N))
    (w : Prepared X sp hp j q.ev q.w.configured.geometry q.w.configured.size s
      (Patch.sizeFee F book θ C M) r γ C₀ z.resolution.b m v e)
    {O : Atlas.Instrument z.resolution (Index Q Δ p)} {Q₀ : FieldLaw 2}
    (h : Micro (P := z.P) (Cell (z.resolution.width N) → low Q Δ p)
      (q.path z.resolution N g₀ c h₀ hw) (O.grid N) Q₀)
    (t₀ : Reflection h)
    (hs : h.sign = Spherical.Projection.bundle (fun _ => Coordinate.spin sp p))
    (hr : h.read = Coupling.Letter.read j z.plan.k z.resolution N)
    (hl : t₀.low = Spherical.Projection.Orientation.low (z.resolution.width N) (low Q Δ p))
    (hf : ∀ i, t₀.field i =
      (Grid.Orbit.spatial (z.resolution.width (N-i)) z.plan.ha (Mass X.F u)).isometry)

local notation "χ" => z.resolution
local notation "J₀" => Coupling.start j q.w.configured.geometry q.w.configured.size mesh
  t.δ z.plan.ha
local notation "fee₀" => Coupling.Letter.fee j z.plan.k
local notation "α₀" => z.a.u (3-t.δ)
local notation "C₂" => (4*r.K^2)
local notation "A₁" => fun l => Reference.Locality.weight (V := fun _ => U)
  (Spherical.Projection.rate (z.resolution.width N) τ (z.resolution.radius N) (z.resolution.center N l))
local notation "T₁" => fun l i => Terms.weight (z.resolution.width (N-i)) z.plan.ha (W) τ
  (z.resolution.radius N) (z.resolution.center N l)

namespace Config

include w hs hr hl hf in
theorem routes (hd : 3 ≤ d) (hγ : 0 ≤ γ) (ht : τ ∈ Set.Icc (0:ℝ) (Real.log 2))
    (hb : Stride r z.resolution.b M.exponent z.plan.p z.plan.D z.plan.δ K z.a.σ d)
    (ho : Stride r z.resolution.b M.exponent z.plan.p z.plan.D z.plan.δ K z.a.σ (3+4*γ)) :
    Route.NeutralLift h t₀ J₀ C₂ e ∧
    Route.MagneticLift h t₀ J₀ (stop z.P.k N) C₂ e α₀ fee₀ τ A₁ T₁ := by
  obtain ⟨⟨q₀⟩,⟨q₁⟩⟩ := Chamber.paths (χ) N (q.sequence (χ) N g₀ c) mesh w hd hγ ht hb ho
    (q.certified (χ) N g₀ c)
  have hα : α₀ = Channel.factor X (m+1) v := by
    rw [Schedule.u,Channel.factor,q.w.height,z.equal.1,q.w.steps,q.w.record.ratio]
  rw [hα,← q.w.height]
  constructor
  · exact q₀.neutral (Chamber.Segment.full (χ) N r.small) h hs
      (q.sign (χ) N g₀ c h₀ hw) (q.zero (χ) N g₀ c h₀ hw) t₀ hl hf z.equal.1 rfl
  exact q₁.magnetic (Chamber.Segment.first (χ) N r.small ht.2) h hs
    (q.sign (χ) N g₀ c h₀ hw) (fun i => q.zero (χ) N g₀ c h₀ hw (Chamber.take (χ) N i))
    t₀ hl hf j z.plan.k hr z.equal.1 rfl

end Config

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Actual
end
