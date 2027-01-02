module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Actual.Path
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution.Raw.Transport

/-! Every nontrivial refinement reads the microscopic surface through
the same terminal graph functional as the pressure trajectory. -/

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

open Shield.Frontier.Letter.Activation.Record.Arc.Surface (State charge)
open Convolution.Raw.Surface (erase evaluate_lift)
open Mixed.Magnetic.Raw (globalAt)

variable {I Z : Type} {a : Wide} (ha : M.loss ≤ a.val)
    (T : Table.Map (State I Z M (χ.width N)))
    (hT : ∀ w, charge a w * T w = globalAt t M w.2.val)

local notation "L₀" => Convolution.lift M (Reading.step_pos (χ.width_pos N)) σ
local notation "U₀" => Letter.Period.Magnetic.N (State I Z M (χ.width N))

namespace Config

include q g₀ in
theorem window (hN : 0 < N) : Reading.Window M (χ.width (N-N)) χ.N (χ.b^N) := by
  refine ⟨g₀.pos,?_,q.w.configured.geometry.large,g₀.radius,?_⟩
  · exact z.budget.charge.scale.trans (le_self_pow₀ (zero_lt_one.trans χ.hb) hN.ne')
  rw [Nat.sub_self,Atlas.Resolution.width,pow_zero,mul_one]

include hT

theorem evaluate (hN : 0 < N) (u₀ : U₀) :
    Letter.Period.Magnetic.N.eval _ u₀ T =
      (ψ) ((L₀) (erase M (χ.width N) a ha u₀)) :=
  evaluate_lift ha c (q.symm g₀ c) (q.window χ N g₀ hN) χ.hN (χ.width_pos N) T hT u₀

theorem evaluate_sum (hN : 0 < N) (u₀ : U₀)
    (f : Finset (Cell (χ.width N)) → Letter.Period.Magnetic.N Graph)
    (hf : ∑ i ∈ univ.powerset, (L₀) (f i) = (L₀) (erase M (χ.width N) a ha u₀)) :
    ∑ i ∈ univ.powerset, (ψ) ((L₀) (f i)) = Letter.Period.Magnetic.N.eval _ u₀ T := by
  rw [← map_sum,hf,q.evaluate χ N g₀ c ha T hT hN]

end Config

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Actual
end
