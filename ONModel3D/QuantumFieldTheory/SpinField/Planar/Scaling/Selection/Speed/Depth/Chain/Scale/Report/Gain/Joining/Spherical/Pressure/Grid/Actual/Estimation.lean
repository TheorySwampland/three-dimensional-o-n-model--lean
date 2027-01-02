module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Actual.Trace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Weight
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The traced magnetic source is odd on the full canvas. If the physical
test was cut to one cap, the true spatial weight costs at most a fixed
constant through the requested stop. -/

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

open Hard (Division Disk Admissible)
open Pressure.Hard.Control (scale)
open Pressure.Convolution (Carried)
open Pressure.Convolution.Raw (Priced)
open QFTInfra.Foundation (Point)
open Atlas.Cell (Digit child)
open Mark (negative)
open Mark.Orbit (push)

variable {D P ξ ε : ℝ} {f : SpinTest 2}

local notation "σ" => (1/(n:ℝ))
local notation "ρ" => (1/((n*b:ℕ):ℝ))
local notation "cost₀" => Coupling.coefficient X (S) M K (H) s C₀
local notation "power₀" => Hard.Control.motionFee X (cost₀) D
local notation "probe₀" => (‖Spherical.Projection.Stream.coordinate X.m‖ *
    Registration.Patch.capCost M K (τ₀) (H) s)

variable (h : q.Charge D P ξ)
local notation "r₁" => q.permitted g h
local notation "r₂" => q.permitted (q.w.fine g) h

variable {y : Body n z.ha (Spherical.Projection.Carrier.Common (Mass X.F u))}

theorem traced_size (hε : 0 ≤ ε) (hy : q.Traced g a h ε f y) :
    ‖y‖ ≤ Real.exp (4*z.k:ℝ)*P*ε*scale n t.δ := by
  obtain ⟨u₀,Y,hY,rfl⟩ := hy
  rw [norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le,Hard.fill_norm]
  have hp := h.cost.positive
  have hx := Hard.Control.scale_pos g.pos t.δ
  refine le_trans (mul_le_mul_of_nonneg_left
    ((pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ P*ε*scale n t.δ)).mpr hY.bound)
    (Real.exp_pos _).le) ?_
  exact le_of_eq (by ring)

theorem traced_sign (hy : q.Traced g a h ε f y) :
    Grid.Orbit.Sign.action n z.ha (σ₀) y = -y := by
  obtain ⟨_,Y,hY,rfl⟩ := hy
  rw [map_smul]
  exact (congrArg (fun x => Real.exp (4*z.k:ℝ) • x) (Hard.fill_odd z.ha Y
    (σ₀).toContinuousLinearEquiv.toContinuousLinearMap hY.odd)).trans (smul_neg _ _)

variable (χ : Atlas.Resolution) (N : ℕ) (j : Fin (χ.count N))

theorem nearby (x : Cell n) (hx : Hard.Near (χ.cut N j f) x)
    (hr : 4 / (n:ℝ) ≤ χ.radius N) :
    dist x.center (χ.center N j) ≤ 2*χ.radius N := by
  obtain ⟨w,hw,hh⟩ := hx
  have hu : (χ.window N).χ j w ≠ 0 := by
    intro hz
    exact hw (by rw [Atlas.Resolution.cut_apply,hz,zero_smul])
  rw [dist_comm] at hh
  rw [div_eq_mul_one_div] at hr
  exact le_trans (dist_triangle _ (Atlas.embed w) _)
    (by linarith only [hh,hr,(χ.window N).near j w hu,χ.fine_le N])

theorem traced_weight {τ : ℝ} (ht : 0 ≤ τ)
    (hr : 4 / (n:ℝ) ≤ χ.radius N)
    (hy : q.Traced g a h ε (χ.cut N j f) y) :
    ‖Terms.weight n z.ha (W) τ (χ.radius N) (χ.center N j) y‖ ≤
      Real.exp (2*τ) * ‖y‖ := by
  obtain ⟨_,Y,hY,rfl⟩ := hy
  rw [Terms.weight,map_smul,Hard.fill_weight,norm_smul,norm_smul,
    Hard.fill_norm,Hard.fill_norm,mul_left_comm (Real.exp (2*τ))]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  by_cases he : Y i = 0
  · simp only [he,smul_zero,norm_zero]
    positivity
  rw [norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le]
  refine mul_le_mul (Real.exp_le_exp.mpr ?_) (norm_le_pi_norm Y i) (norm_nonneg _)
    (Real.exp_pos _).le
  rw [Spherical.Projection.rate,div_le_iff₀ (χ.pos N)]
  exact (mul_le_mul_of_nonneg_left (nearby χ N j i (hY.near i he) hr) ht).trans_eq (by ring)

end Config

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Actual
end
