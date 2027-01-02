module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Actual.Path
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Common volume bound and weighted estimate for the measured orbit.
Only the final level contributes the extra normalization. -/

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

def volume (χ : Atlas.Resolution) (d : ℕ) : ℝ := 8*(2*(χ.N:ℝ))^3 + d

theorem volume_nonneg (χ : Atlas.Resolution) (d : ℕ) : 0 ≤ volume χ d := by
  unfold volume
  positivity

theorem count_bound (χ : Atlas.Resolution) (d j : ℕ) :
    (χ.count j:ℝ) ≤ volume χ d * ((χ.b:ℝ)^3)^j := by
  rw [χ.count_eq,volume]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Nat.cast_nonneg _)) (by positivity)

namespace Config

local notation "T₁" => q.path χ N g₀ c h₀ hw
local notation "end₀" => q.last χ N g₀ c h₀ hw

theorem count_bound (i : ℕ) :
    ((T₁).count i : ℝ) ≤ volume χ z.pad * ((χ.b:ℝ)^3)^(N-i) := by
  rw [q.count,Nat.cast_add,χ.count_eq,volume,add_mul]
  refine add_le_add le_rfl ?_
  have hb : 1 ≤ (χ.b:ℝ) := by exact_mod_cast χ.hb.le
  have he : Balance.Padded.extra N z.pad i ≤ z.pad := by
    unfold Balance.Padded.extra
    split
    · exact Nat.zero_le _
    exact le_rfl
  exact (Nat.cast_le.mpr he).trans (le_mul_of_one_le_right (Nat.cast_nonneg _)
    (one_le_pow₀ (one_le_pow₀ hb)))

open Reference.Intermediate (stop)

theorem localized {τ : ℝ} (ht : 0 ≤ τ) (hs : τ*z.width ≤ 1/8)
    (i : Fin (stop χ.k N)) (y : Atlas.Space)
    {v : Body (χ.width (N-i.val)) z.ha (Carrier.Common (Mass X.F u))} (hv : ‖v‖ ≤ R)
    (u₀ : Body (χ.width (N-i.val)) z.ha (Carrier.Common (Mass X.F u))) :
    ‖Terms.weight (χ.width (N-i.succ.val)) z.ha (W) τ (χ.radius N) y
      (((T₁).D i.val v - (T₁).D i.val 0) u₀)‖ ≤
      Distance.price R (2*(2*z.Z)) * ‖v‖ *
        ‖Terms.weight (χ.width (N-i.val)) z.ha (W) τ (χ.radius N) y u₀‖ := by
  let j := Chamber.take χ N i
  have hn : 1 ≤ χ.radius N * (χ.width (N-i.succ.val):ℝ) :=
    (div_le_iff₀ (Nat.cast_pos.mpr (χ.width_pos _))).mp
      ((Spherical.Projection.Tower.Path.first χ N (by norm_num : (1:ℝ) ≤ 4)
        (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))).close i.succ)
  have hd : (T₁).D i.val = Balance.mean ((X₀) i.val).flip
      (Balance.push ((X₀) i.val).flip ((X₀) i.succ.val).flip)
        ((F₁) i.val j.isLt).step.derivative :=
    Balance.Padded.derivative (X₀) (F₁) z.pad (end₀) i.val j.isLt
  rw [hd]
  exact q.weighted ((g₁) i.succ.val) ((a₁) i.succ.val) ((h₁) i.succ.val) g₀ c
    ((g₁) i.val) ((a₁) i.val) ((h₁) i.val)
    (Spherical.Projection.Tower.Path.consecutive χ (le_refl N) j)
    (q.outlet χ N g₀ j) (multiple χ N i.succ.val) ht hs (χ.pos N) hn y hv u₀

end Config

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Actual
end
