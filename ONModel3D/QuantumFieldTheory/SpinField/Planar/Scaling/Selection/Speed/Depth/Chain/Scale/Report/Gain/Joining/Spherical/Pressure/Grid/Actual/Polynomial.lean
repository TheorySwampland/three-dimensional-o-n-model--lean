module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Actual.Observed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Actual.Flux
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard.Sum

/-! Read the exact hard-core polynomial on the same sequence of measured
boards. The terminal test, unscaled microscopic packet, and generating
series all use the one measured sample. -/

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

local notation "Φ" => q.flux χ N g₀ c h₀ hw h
open MeasureTheory

theorem polynomial (f : SpinTest 2)
    (hi : ∀ n, ∀ i : Fin n → Fin 2, Integrable (Moment.density t.K (fun _ => f) i)) :
    (T₁).Z 0 ((Φ) 0 f) = Hard.polynomial χ N z.width t.K f := by
  have hn : χ.width (N-N) ≤ χ.width N :=
    Nat.le_of_dvd (χ.width_pos N) (multiple χ N 0)
  rw [flux_zero,q.measured χ N g₀ c h₀ hw 0 _
    (q.origin_mem ((g₁) 0) ((a₁) 0) ((h₁) 0) h (χ₀) f)]
  refine (q.origin_sum ((g₁) 0) ((a₁) 0) h (χ₀) f σ (ψ)).trans ?_
  exact (Hard.exact_sum M χ N c (q.permitted ((g₁) 0) h) f (q.symm g₀ c)
    g₀.pos hn q.room z.budget.charge.threshold q.w.configured.ready.fit z.ha hi).symm

theorem flux_weighted {τ : ℝ} (ht : 0 ≤ τ) (hε : 0 ≤ ε) (hf : Hard.Small ε f)
    (i : Fin (Reference.Intermediate.stop χ.k N+1)) (j : Fin (χ.count N)) :
    ‖Terms.weight (χ.width (N-i.val)) z.ha (W) τ (χ.radius N) (χ.center N j)
        ((Φ) i.val (χ.cut N j f))‖ ≤
      Real.exp (2*τ) * ((cost₁)*ε*((χ.b:ℝ)^(-(3-t.δ)))^(N-i.val)) := by
  have hi : i.val ≤ N := by
    have := Reference.Intermediate.add χ.k N
    omega
  have hr : 4/(χ.width (N-i.val):ℝ) ≤ χ.radius N :=
    (Spherical.Projection.Tower.Path.first χ N (le_refl 4)
      (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))).close i
  have hu := hf.cut χ N j
  exact (q.traced_weight _ _ h χ N j ht hr
    (q.trace χ N g₀ c h₀ hw h hε hu i.val hi)).trans
      (mul_le_mul_of_nonneg_left (q.charged χ N g₀ c h₀ hw h hε hu i.val hi)
        (Real.exp_pos _).le)

end Config

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Actual
end
