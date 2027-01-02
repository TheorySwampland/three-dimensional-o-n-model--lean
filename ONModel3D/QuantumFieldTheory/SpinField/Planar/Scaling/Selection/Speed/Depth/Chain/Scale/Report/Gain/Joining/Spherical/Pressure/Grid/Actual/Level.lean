module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Actual.Plan
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Layer.Path

/-! Place the measured outlets on the complete depth sequence. Only
the final mesh uses the terminal outlet. The extension after the final
mesh is constant in width and has no transport step. -/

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

theorem multiple (i : ℕ) : χ.width (N-N) ∣ χ.width (N-i) := by
  rw [Nat.sub_self,Atlas.Resolution.width,pow_zero,mul_one]
  exact dvd_mul_right _ _

namespace Config

include q g₀ in
theorem mesh (i : ℕ) : Patch.Mesh M K (χ.width (N-i)) := by
  by_cases hi : i ≤ N
  · exact q.w.mesh (F₀) g₀ ⟨i,Nat.lt_succ_of_le hi⟩
  rw [Nat.sub_eq_zero_of_le (le_of_not_ge hi)]
  rw [Nat.sub_self] at g₀
  exact g₀

def gate (i : ℕ) : Patch.Outlet M K (τ₀) (H) s (χ.width (N-i)) :=
  if hi : i ≤ N then q.w.atLevel (F₀) g₀ ⟨i,Nat.lt_succ_of_le hi⟩
  else Patch.terminal M K (τ₀) (H) s _ q.w.price.pos (abs_nonneg _)

theorem natural (i : ℕ) : Coupling.Natural (S) (Coupling.lookup X (q.gate χ N g₀ i)) := by
  by_cases hi : i ≤ N
  · erw [gate,dite_eq_left hi]
    exact q.w.level_natural (F₀) g₀ ⟨i,Nat.lt_succ_of_le hi⟩
  erw [gate,dite_eq_right hi]
  exact Coupling.terminal_natural X sp _ _

theorem outlet (i : Fin N) :
    castOutlet (Spherical.Projection.Tower.Path.consecutive χ (le_refl N) i)
      (q.gate χ N g₀ i.val) = q.w.outlet (q.mesh χ N g₀ i.succ.val) := by
  erw [gate,dite_eq_left i.isLt.le]
  exact q.w.current (F₀) g₀ i

end Config

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Actual
end
