module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Lifting.Comparison
import Mathlib.Tactic.Positivity

/-! For each moment order take the same bound on the center
and the nearby columns. The center itself need not be a trial. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate

open Filter Finset MeasureTheory Reference
open Meet.Reading (Hilbert)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Carrier.Contact (Words Follows)
open Spectrum (Base Admitted)
open Joining.Lifting (Frame)
open scoped Classical Topology Ring

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m n N k a : ℕ} {q : Letters A} {L : Channel (width m) A}
    {β : Group3 →* Equiv.Perm A} {x : Base β L q}
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {C H c d e : ℝ}
    {I : Type} {l : Filter I} {p : I → Letters A} {y : ∀ i, Base β L (p i)}
    {M : ℕ → Hilbert q →ₗ[ℝ] F} {R : ∀ i, ℕ → Hilbert (p i) →ₗ[ℝ] F}

open Carrier.Tier (Slim)
open Carrier.Balance (FixedOn NormLE slim_lower)
open Real (exp log)

open Joining.Lifting.Change (Chart Rate)

variable [Nonempty A] [FiniteDimensional ℝ F]
    {w : Panel β F N} {D : F ≃ₗ[ℝ] F}
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {J : F ≃ₗ[ℝ] G}
    {B κ c₀ C₀ : ℝ}

local notation "f₀" => w.frame x (M N) D
local notation "f₁" => fun i => w.frame (y i) (R i N) D

def AllOrders (f : Frame x F) : Prop :=
  ∀ k ≥ (2:ℕ), ∃ c > (0:ℝ), ∃ P > (0:ℝ), ∃ e ≥ (0:ℝ), f.Crude (4*k) c P e

structure Center (x : Base β L q) (M : ℕ → Hilbert q →ₗ[ℝ] F)
    (w : Panel β F N) (D : F ≃ₗ[ℝ] F) (J : F ≃ₗ[ℝ] G) (B : ℝ) : Prop where
  seed : ∀ z, M N (w.seed x z) = z
  chart : Chart J B
  detect : ∀ {a : ℕ} {C : ℝ} (u : (w.frame x (M N) D).Coordinates a N C), u.read = M →
    0 ≤ C → AllOrders (w.frame x (M N) D) →
    u.Updates ∧ (w.frame x (M N) D).Detected ∧ Rate J D 0

variable {f : Frame x F} {g : ∀ i, Frame (y i) F}

omit [FiniteDimensional ℝ F] in
theorem shared [l.NeBot] (hp : Words l p q) (hw : 1 ≤ (width m:ℝ)) (hc : 0 < c₀)
    (hH : 0 < H)
    (hg : ∀ i, GrowthBound (y i) c₀ C₀) (hu : ∀ i, (g i).Supported N H)
    (hs : ∀ z, Follows l p q (fun i => (g i).seed z) (f.seed z))
    (k : ℕ) (hk : 2 ≤ k) :
    ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∃ e ≥ (0:ℝ),
      f.Crude (4*k) c C e ∧ ∀ i, (g i).Crude (4*k) c C e := by
  have h₄ : 2 ≤ 4*k := by omega
  have h₀ := Lifting.Frame.slope_pos h₄ hc
  have h₁ := Lifting.Frame.amount_pos N (4*k) c₀ C₀ hH
  have hi (i) := hg i (hu i) hH h₄
  exact ⟨_,h₀,_,h₁,3*log (width m:ℝ),mul_nonneg (by norm_num) (Real.log_nonneg hw),
    crude_limit hp h₄ h₀ hi hs,hi⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate
end
