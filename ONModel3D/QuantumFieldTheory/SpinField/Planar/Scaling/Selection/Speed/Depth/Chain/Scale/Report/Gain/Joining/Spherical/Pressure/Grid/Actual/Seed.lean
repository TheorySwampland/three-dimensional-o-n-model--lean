module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Actual.Evaluate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Actual.Expansion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Seed.Result

/-! The original exponential discount is placed in the input vector
before the global Taylor expansion. The terminal reading is therefore
the physical polynomial in exactly the coefficients used by the instrument. -/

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

open Shield.Frontier.Letter
open Shield.Frontier.Letter.Activation.Record.Arc
open Acceleration.Start
open Equator.Rigid (normalizedKernel)
open Pressure.Convolution.Raw.Surface (erase)

variable {I Z : Type} {a₀ θ₀ : Wide}
    (hm : M.loss ≤ θ₀.val) (hθ : 32^3*θ₀.val ≤ j.θ.val)
    (ha : M.loss ≤ a₀.val)
    (y : Finset (Fin (χ.count N)) → Activation.Label I Z)
    {L₀ : Global.Kernel I Z M (χ.width N)}
    {R₀ : Global.Reading I Z M (χ.width N)}
    {h₂ : ℕ} {B₁ α : ℝ} (hb : Global.Bound a₀ θ₀ h₂ B₁ L₀)
    (hd : Global.Natural a₀ θ₀ L₀)
    (hr : Global.Scaled a₀ θ₀ R₀) (hV : Global.Velocity a₀ θ₀ L₀ R₀)
    (hα : |α| * Global.Bound.rate B₁ a₀ θ₀ < 1)
    {T : Table.Map (Surface.State I Z M (χ.width N))}
    (hs : HasSum (fun k => α^k • R₀ a₀ k) T)
    (ht : Summable fun k => ‖α^k • R₀ a₀ k‖)
    (hT : ∀ w, Surface.charge a₀ w * T w = Mixed.Magnetic.Raw.globalAt t M w.2.val)
    (D : Module.End ℝ (κ → ℝ))
    (hbase : ∀ w : Surface.State I Z M (χ.width N), Surface.charge θ₀ w * R₀ θ₀ 0 w =
      w.2.val.value (Graph.chosen M.guard F.ratio.val w.2.val) book
        (Grade.law (normalizedKernel Q) Δ) D F)

local notation "discount" => Coupling.Letter.discount z.k
local notation "orders" => Global.Seed.order hm j q.w.configured.geometry q.w.configured.size
  hθ χ N ((g₁) 0)
local notation "L₂" => Convolution.lift M (Reading.step_pos (χ.width_pos N)) σ
local notation "f₂" => (Finset Y → F₃ → Letter.Period.Magnetic.N Graph)

theorem discounted (k : ℕ) (x : F₃) :
    Global.Seed.argument j χ N (Coupling.Letter.discount k • x) =
      Coupling.Letter.source j k χ N x := by
  funext i
  rw [Global.Seed.argument,Pi.smul_apply,map_smul,Coupling.Letter.source_eq,
    Coupling.Letter.input_eq]

namespace Config

include hd hr hV hα hs ht hT hbase in
theorem original (hN : 0 < N) (hμ : μ = (128*K)⁻¹) (hη : 0 < η.val)
    (f : f₂) (x : F₃)
    (hf : ∑ j ∈ univ.powerset, (L₂) (f j x) =
      (L₂) (erase M (χ.width N) a₀ ha
        (hb.value ((orders) (discount • x) y) α))) :
    ∑ i ∈ univ.powerset, (ψ) ((L₂) (f i x)) =
      ((O₀).grid N).polynomial (normalizedLaw Q) ((L₁) x) := by
  refine (q.evaluate_sum χ N g₀ c ha T hT hN _ (fun i => f i x) hf).trans ?_
  have he := Global.Seed.reverse hm j q.w.configured.geometry q.w.configured.size
    hθ χ N hμ ((g₁) 0) book D q.w.configured.ready.fit hη
    (discount • x) y hb hd hr hV hα hs ht hbase
  rw [discounted] at he
  exact he

end Config

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Actual
end
