module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Actual.Estimation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Actual.Estimate
import Mathlib.Tactic.Positivity

/-! Follow the true one-leg source under the zero-input derivative of
each measured transfer. The representing division changes but the
physical exterior tests are preserved at every step. -/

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

variable {D P ξ ε : ℝ} {f : SpinTest 2} (h : q.Charge D P ξ)
local notation "T₁" => q.path χ N g₀ c h₀ hw
local notation "χ₀" => Hard.partition χ N
local notation "u₀" => q.origin ((g₁) 0) ((a₁) 0) h χ₀
local notation "cost₁" => (Real.exp (4*z.k:ℝ)*P)

def flux : ∀ i : ℕ, SpinTest 2 →L[ℝ] Body (χ.width (N-i)) z.ha (W) :=
  Nat.rec (motive := fun i => SpinTest 2 →L[ℝ] Body (χ.width (N-i)) z.ha (W))
    (u₀) (fun i T => ((T₁).D i 0).comp T)

local notation "Φ" => q.flux χ N g₀ c h₀ hw h

theorem flux_zero : (Φ) 0 = (u₀) := rfl

theorem flux_next (f : SpinTest 2) (i : ℕ) : (Φ) (i+1) f = (T₁).D i 0 ((Φ) i f) := rfl

theorem trace (hε : 0 ≤ ε) (hf : Hard.Small ε f) (i : ℕ) (hi : i ≤ N) :
    q.Traced ((g₁) i) ((a₁) i) h ε f ((Φ) i f) := by
  induction i with
  | zero =>
    rw [flux_zero]
    exact q.begin_trace _ _ ((h₁) 0) h (χ₀) hε hf
  | succ i ih =>
    let j : Fin N := ⟨i,hi⟩
    rw [flux_next,q.zero χ N g₀ c h₀ hw j]
    exact q.transport ((g₁) (i+1)) ((a₁) (i+1)) ((h₁) (i+1)) (ψ) h
      ((g₁) i) ((a₁) i) (Spherical.Projection.Tower.Path.consecutive χ (le_refl N) j)
      (q.outlet χ N g₀ j) hε hf _ (ih (Nat.le_of_succ_le hi))

theorem charged (hε : 0 ≤ ε) (hf : Hard.Small ε f) (i : ℕ) (hi : i ≤ N) :
    ‖(Φ) i f‖ ≤ (cost₁)*ε*((χ.b:ℝ)^(-(3-t.δ)))^(N-i) := by
  have hp := h.cost.positive
  refine (q.traced_size ((g₁) i) ((a₁) i) h hε (q.trace χ N g₀ c h₀ hw h hε hf i hi)).trans ?_
  exact mul_le_mul_of_nonneg_left (Hard.Control.scale_mesh χ _ h.rate.upper) (by positivity)

theorem odd (f : SpinTest 2) (i : ℕ) (hi : i ≤ N) :
    (T₁).sign i ((Φ) i f) = -(Φ) i f := by
  rw [sign]
  exact q.traced_sign ((g₁) i) ((a₁) i) h (q.trace χ N g₀ c h₀ hw h
    (apply_nonneg _ _) (Hard.test_small f) i hi)

end Config

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Actual
end
