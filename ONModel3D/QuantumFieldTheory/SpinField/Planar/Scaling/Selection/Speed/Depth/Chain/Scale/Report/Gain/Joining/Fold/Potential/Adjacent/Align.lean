module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Adjacent.Install
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Adjacent.Detector

/-! Place the two physical fields and their cropped detector rows on the very same moving interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Adjacent

open Filter Finset MeasureTheory NonGaussian Reference Asymptotics
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Critical
open Meet (window PositiveScale depth)
open Meet.Reading (positive Hilbert)
open Chain.Scale.Report.Gain.Carrier.Balance (display)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Chain.Scale.Report.Gain.Carrier.Spin.Run (chain)
open Selection.Letter.Packet.Field (Model)
open Actual.Jet (Fields Laws)
open Actual.Residual (slice slot after)
open Actual.Overlap (Setting)
open Actual.Overlap.Neighbor (Position)
open Real (exp)
open scoped Classical Topology

local notation "Time" => ℕ × ℤ

variable {A X : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m : ℕ} {Q : FieldLaw 2} {Δ : ℝ} {v : Model Q Δ m A}
    {g l : Filter ℕ} {w y : ℕ → ℝ} {Z : ℕ → Letters A} {D : Detector A X}
    {κ : ℝ} {hκ : 0 < κ} {r : Route A (Recovery.Letter.Word A m)} {f : ℕ → Update.Layers A}
    {S j : ℕ → ℕ} {χ : ∀ s, ℕ → X → Reverse.Row A (S s)}
    (p : Profile v g w Z D hκ r f S χ)

open Actual.Overlap (Trial)
open Actual.Overlap.Neighbor (index panel reset turn)
open Actual.Overlap

variable {n k : ℕ} {x : ℕ → X}
local notation "q₁" => index Z j
local notation "q₂" => index Z (Neighbor.next j)
local notation "S₀" => panel S j
local notation "π₁" => (fun s => min_le_left (S (j s)) (S (Neighbor.next j s)))
local notation "π₂" => (fun s => min_le_right (S (j s)) (S (Neighbor.next j s)))
local notation "σ₀" => scan p j x y n
local notation "H₁" => Placement.field hκ p.lower p.Y p.R j y (turn y x) n ∘ after
local notation "H₂" => Placement.field hκ p.lower p.Y p.R (Neighbor.next j) y (reset y σ₀) n
local notation "G₁" => Overlap.crop (S := S ∘ j) (S' := S₀) π₁
  (fun i => Placement.row p.F p.R j y (turn y x) n (after i))
local notation "G₂" => Overlap.crop (S := S ∘ Neighbor.next j) (S' := S₀) π₂
  (Placement.row p.F p.R (Neighbor.next j) y (reset y σ₀) n)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 4096 in
theorem align [FiniteDimensional ℝ X] (hj : Tendsto j l g) (hj' : Tendsto (Neighbor.next j) l g) (hy : PositiveScale l y)
    (hr : window y =o[l] fun s => (p.R (j s):ℝ))
    (hr' : window y =o[l] fun s => (p.R (Neighbor.next j s):ℝ))
    (hpush : Overlap.Pushed l y j v.interior p.R p.F)
    (hx : ∀ᶠ s in l, ‖x s‖ ≤ 1) (hn : 0 < n)
    (hS : Setting p.ν p.δ v.interior v.U.letter l y q₂ S₀) :
    ∃ T T',
      Trial v.interior v.U.letter hκ l y (q := q₂) (fun _ => p.hz _) (fun _ => p.hh _)
        S₀ H₁ G₁ T n ∧
      Trial v.interior v.U.letter hκ l y (q := q₂) (fun _ => p.hz _) (fun _ => p.hh _)
        S₀ H₂ G₂ T' n ∧
      ∀ᶠ s in l, ‖Reverse.center D p.W.sites (Neighbor.floor p.geometry.floor j s) (G₁ (s,0)) -
        Reverse.center D p.W.sites (Neighbor.floor p.geometry.floor j s) (G₂ (s,0))‖ ≤ y s^n := by
  have h₁ := Neighbor.position p.geometry hj hy hr (Neighbor.turn_small hy hx)
  have h₂ := Neighbor.position p.geometry hj' hy hr' (scan_unit p hj hy hpush hx n)
  obtain ⟨u₁,v₁⟩ := Neighbor.attach h₁ p.series p.physical p.steps (fun _ => p.hz _) (fun _ => p.hh _) hn
  obtain ⟨u₂,v₂⟩ := Neighbor.attach h₂ p.series p.physical p.steps (fun _ => p.hz _) (fun _ => p.hh _) hn
  have h₃ := Neighbor.shift hy u₁ v₁
  obtain ⟨T,ht⟩ := install h₃.1 h₃.2 hS (Neighbor.index_step Z j) p.physical le_rfl π₁ hn
    (hz := fun _ => p.hz _) (hh' := fun _ => p.hh _)
  obtain ⟨T',ht'⟩ := install u₂ v₂ hS rfl p.physical le_rfl π₂ hn
    (hz := fun _ => p.hz _) (hh' := fun _ => p.hh _)
  refine ⟨T,T',ht,ht',?_⟩
  filter_upwards [Neighbor.second_exact p.series σ₀ hy hj' hn,near_detector p hj hy hpush hx n n] with s he hs
  have hu := Neighbor.first_exact p.series j x y n s
  simp only [Overlap.crop,hu,he.1,Neighbor.lift_center,he.2]
  exact hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Adjacent
end
