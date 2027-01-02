module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Decay.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Residue.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Tile.Integral
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Integrate the absolute coefficients on the true half-open shell after canceling its normalized inverse-cube volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Decay

open Critical Filter Finset MeasureTheory Real PowerSeries Network
open WordJet (Direction testNorm)
open Network.Flow (Frame Tuning)
open QFTInfra.Foundation (Point radius)
open Lag.Puncture.Tile (address)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Lag.Endcap
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {N : Tuning κ} {i : Fin F.ends.count}
    {m j n k : ℕ} {g a : Spacing} {c : Site} {z : Point 2}

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Reference.Expansion ℕ A X}
    {V : ℕ → ∀ j : ℕ, X → X → (↥(box (j^2)) → A) → Direction}
    {mark : Fin 2 → A → ℝ} {s : ℕ} {x y : X}

open Lag.Puncture.Tile (tiles mem_tiles)
local notation "a₀" => Signal.step F j
local notation "R₀" => wall F N g n
local notation "C₀" => column F mark U V s j x y g i k
local notation "f₀" => response F mark U V s j x y g i
local notation "v₀" => Letter.Period.Magnetic.Recovery.Local.Grid.unit

theorem measure (F : Frame κ) (N : Tuning κ) (g : Spacing) (n : ℕ) :
    volume (shell F N g n) ≠ ⊤ ∧
      volume.real (shell F N g n) ≤ v₀ * (wall F N g n * F.ratio.val)^3 := by
  apply Lag.Puncture.Tile.bound (z := 0) (mul_pos (wall_pos ..) F.ratio.property)
  intro z hz
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (Collision.norm_le_radius z).trans (shell_mem.mp hz).2.le

theorem integrable (hf : Flow.Fit F) (hs : 1 ≤ scale a₀ g) :
    IntegrableOn C₀ (shell F N g n) := by
  let S := box ⌈2*(R₀/(a₀).val)*F.ratio.val⌉₊
  have h : shell F N g n ⊆ tiles (a₀).val 0 S := by
    intro z hz
    exact mem_tiles.mpr (mem_box_norm.mpr ((band hf hs hz).upper.trans (Nat.le_ceil _)))
  exact (Lag.Puncture.Tile.integrable (a₀).property 0 S
    (fun c => ((a₀).val^3)⁻¹ * coeff k (f₀ c))).mono_set h

theorem integral {D : ℝ} (hD : 0 ≤ D)
    (hf : Flow.Fit F) (hs : 1 ≤ scale a₀ g) {k' : ℕ} (hk : k ≤ k')
    (h : ∀ c, Band F N a₀ g n c → testNorm k' 1 (f₀ c) ≤ D*(‖c‖^3)⁻¹) :
    (∫ z in shell F N g n, |C₀ z|) ≤ v₀ * F.ratio.val^3 * 64 * D := by
  have hu := wall_pos F N g n
  have ha : 0 < ((a₀).val^3)⁻¹ := inv_pos.mpr (pow_pos (a₀).property _)
  have hb (z : Point 2) (hz : z ∈ shell F N g n) :
      |C₀ z| ≤ 64/R₀^3*D := by
    have ha' := band hf hs hz
    change |((a₀).val^3)⁻¹ * coeff k (f₀ _)| ≤ _
    rw [abs_mul,abs_of_pos ha]
    refine (mul_le_mul_of_nonneg_left ((Residue.observe hk).trans (h _ ha'))
      ha.le).trans ?_
    rw [mul_comm D,← mul_assoc]
    exact mul_le_mul_of_nonneg_right ha'.cell hD
  obtain ⟨ht,hv⟩ := measure F N g n
  refine (setIntegral_mono_on (integrable hf hs).abs (integrableOn_const ht)
    (measurable_shell F N g n) hb).trans ?_
  rw [setIntegral_const,smul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hv (by positivity)).trans_eq ?_
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Decay
end
