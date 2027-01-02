module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Subchart.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Signal.Price
import Mathlib.Tactic.Linarith

/-! The joined chart only needs the physical plane input and a
pair of prepared tests. Its primitive is simultaneously valid for
the two mesh scales and ignores all exterior atoms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Lever

open Set Metric
open UniqueCFT.Modular (Cyclic)
open Refined.Cell (tile index Resolves algebra anchor envelope wide sheets Fine)
open Refined.Valuation (Grid edge_sub)
open Refined.Refinement (live mem_live forget lift Extends joined Length left right Ignores)
open Refined.Section (Radials Lines distance radial_grid)
open Twist.Subchart (Frame)
open Cap.Signal (mix)
open Cap.Window (Measurement)
open scoped InnerProductSpace

variable {ι η : Type} [DecidableEq ι] [Fintype ι] [DecidableEq η] [Fintype η]
    {T E : Set ℂ} {D : ι → Set ℂ} {L : η → Set ℂ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {x z : Bool → H} {Ω : H} {a b r κ s A : ℝ}
    {f : Bool → Finset (Finset ι) → ℝ} {g : Bool → Finset (Finset η) → ℝ}
    {B : VonNeumannAlgebra H} {u : Cyclic B Ω} {v : Cyclic B.commutant Ω}
    {W : Finset ℂ} {c : Bool → ℝ}

local notation "V" => envelope κ
local notation "D₀" => Sum.elim D L
local notation "A₀" => algebra M V D₀
local notation "I₀" => index V D₀

variable [TopologicalSpace.SeparableSpace H]

theorem join (m : Mesh.Input M Ω) (d : Frame M Ω κ a D E T B)
    (e : Frame M Ω κ b L E T B) (hp : ∀ i, Quarter.Pairs u v (x i) (z i) 1)
    (hx : ∀ i, ‖x i‖ = 1) :
    ∃ l : Bool → Finset (Finset (ι ⊕ η)) → ℝ,
      (∀ i, Restricted A₀ (x i) Ω (Cell.apart (tile V D₀) (distance a b)) (I₀ T) (l i)) ∧
      ∀ i, Ignores (I₀ T) (l i) := by
  have w := joined d.chart e.chart
  have h₁ : Extends M V D D₀ Sum.inl := ⟨d.chart,w,fun _ => rfl⟩
  have hn := Cell.chart_pos d.ratio
  have ht := w.measured m.unit ⟨0,mem_ball_self hn⟩ m.cyclic
  have hv : 0 < min (a/8) (b/8) := lt_min (by linarith only [d.step]) (by linarith only [e.step])
  have hm (p : ℂ) (h : p ∈ T) : M (ball p (2*min (a/8) (b/8))) ≤ B :=
    (m.net.planar.isotone (ball_subset_ball
      (mul_le_mul_of_nonneg_left (min_le_left ..) zero_le_two))).trans (d.room p h)
  choose l h₂ h₃ using fun i => Match.make w ht (Transverse.Circles.ball 0 hn)
    (Refinement.combined d.circles e.circles) (h₁.resolves d.belt)
    hv (Refinement.joined_fine d.chart e.chart d.tiles e.tiles) m.detects hm d.inside
    (hx i) (hp i)
  exact ⟨l,h₂,h₃⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Lever
end
