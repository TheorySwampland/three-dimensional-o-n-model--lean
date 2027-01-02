module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Adjacent.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Adjacent.Vector
import Mathlib.Tactic.Positivity

/-! Identify the two coefficient laws and move the first unrestricted comparison to the common interval. -/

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

open Actual.Residual (scale_slice time_limit next_slice)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Perturb.Pick (evaluate)

variable {τ : ℝ} {ξ : X}
local notation "P₁" => read p j p.Y after q₂
local notation "P₂" => read p (Neighbor.next j) p.Y id q₂
local notation "hh₂" => (fun s : Time => (p.hh _ : Homogeneous (q₂ s)))
local notation "y₀" => (fun s : Time => y (Prod.fst s))

theorem index_right (hj : Tendsto j l g) (hy : PositiveScale l y)
    (hr : window y =o[l] fun s => (p.R (j s):ℝ)) (hτ : 0 < τ) :
    ∀ᶠ s in slice l y τ, Perturb.state p j s = q₁ s := by
  have hx : ∀ᶠ s in l, ‖(fun _ : ℕ => (0:X)) s‖ ≤ 1 := by simp
  exact ((Neighbor.position p.geometry hj hy hr hx).letters τ hτ).mono fun _ h => h.symm

theorem index_left (hj : Tendsto j l g) (hy : PositiveScale l y)
    (hr : window y =o[l] fun s => (p.R (j s):ℝ)) (hτ : 0 < τ) :
    ∀ᶠ s in slice l y τ, Perturb.state p j (after s) = q₂ s := by
  rw [← Neighbor.index_step]
  exact (next_slice hy τ).eventually (index_right p hj hy hr (by positivity : 0 < τ+1))

theorem tested [FiniteDimensional ℝ X] [l.NeBot] (hj : Tendsto j l g) (hj' : Tendsto (Neighbor.next j) l g) (hy : PositiveScale l y)
    (hr : window y =o[l] fun s => (p.R (j s):ℝ))
    (hr' : window y =o[l] fun s => (p.R (Neighbor.next j s):ℝ))
    (hpush : Overlap.Pushed l y j v.interior p.R p.F)
    (hx : ∀ᶠ s in l, ‖x s‖ ≤ 1) (hk : 4 ≤ k) (hn : k+4 ≤ n) (hτ : 0 < τ) :
    Error (slice l y τ) y₀ hh₂ k (fun s =>
      evaluate (P₁ s) (y s.1^8 • x s.1) n (y s.1) -
      evaluate (P₂ s) (reset y σ₀ s.1) n (y s.1)) := by
  let : CompleteSpace X := FiniteDimensional.completeSpace ℝ X
  obtain ⟨_,_,ht⟩ := ordinary p hj hj' hy hr hr' hpush hx hk hn
  have he₁ := index_left p hj hy hr hτ
  have he₂ := index_right p hj' hy hr' hτ
  have hu := sum p (next_slice hy τ) he₁ (fun _ => rfl) hj hy hr (Neighbor.turn_small hy hx)
    (Polynomial.Series.field_converges p.series) n
  have hv := sum p (ρ := id) tendsto_id he₂ (fun _ => rfl) hj' hy hr'
    (scan_unit p hj hy hpush hx n)
    (Polynomial.Series.field_converges p.series) n
  exact (Error.make (ht τ hτ).2).congr
    ((hu.and hv).mono fun s hh => congrArg₂ (· - ·) hh.1 hh.2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Adjacent
end
