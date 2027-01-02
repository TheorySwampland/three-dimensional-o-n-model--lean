module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Adjacent.Index
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Direction.Step
import Mathlib.Tactic.Positivity

/-! Compare the original marked columns modulo translations at the ordinary change of variables. -/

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
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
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

open scoped RealInnerProductSpace
variable [FiniteDimensional ℝ X] {I : Type} [Fintype I] {B : OrthonormalBasis I ℝ X}
    (d : Directions p B)


set_option maxHeartbeats 2300000 in
set_option maxRecDepth 4096 in
theorem modulo [l.NeBot] (hj : Tendsto j l g) (hj' : Tendsto (Neighbor.next j) l g) (hy : PositiveScale l y)
    (hr : window y =o[l] fun s => (p.R (j s):ℝ))
    (hr' : window y =o[l] fun s => (p.R (Neighbor.next j s):ℝ))
    (hpush : Overlap.Pushed l y j v.interior p.R p.F)
    (hx : ∀ᶠ s in l, ‖x s‖ ≤ 1/2) (i : I) (hn : k+13 ≤ n) (hτ : 0 < τ) :
    Error (slice l y τ) y₀ hh₂ k (fun s =>
      evaluate (read p j (d.V i) after q₂ s) (turn y x s.1) n (y s.1) -
      ∑ b, B.toBasis.repr (tangent p j x (B i) y n s.1) b •
        evaluate (read p (Neighbor.next j) (d.V b) id q₂ s) (reset y σ₀ s.1) n (y s.1)) := by
  have hξ (i : I) := (B.orthonormal.norm_eq_one i).le
  have hu := hx.mono fun _ h => h.trans (by norm_num : (1:ℝ)/2 ≤ 1)
  have he₁ := index_left p hj hy hr hτ
  have he₂ := index_right p hj' hy hr' hτ
  have hy₀ := scale_slice hy τ
  have ht := transfer (x := fun s : Time => x s.1) (ξ := B i)
    (g := fun s : Time => change p j x (B i) y n s.1)
    (P := P₁) (F := P₂) (k := k) (m := k+9) (hh := hh₂) B.toBasis hy₀ (by omega)
    (forms p he₁) (forms p (ρ := id) he₂)
    (.of_forall fun s => curve p j x (B i) y n s.1)
    (fun r hr₀ => tested p hj hj' hy hr hr' hpush
      (hx.mono fun _ h => inside h (hξ i) hr₀) (by omega) (by omega) hτ)
  simp only [change_zero] at ht
  have h₁ := column p (hh := hh₂) (next_slice hy τ) he₁ (fun _ => rfl) (d.solved i)
    hj hy hr (Neighbor.turn_small hy hu) (hξ i) (by positivity) k n
  have h₂ (b : I) := column p (ρ := id) (hh := hh₂) tendsto_id he₂ (fun _ => rfl)
    (d.solved b) hj' hy hr' (scan_unit p hj hy hpush hu n) (hξ b) hτ k n
  have hc (b : I) : Bounded (slice l y τ)
      (fun s : Time => B.toBasis.repr (tangent p j x (B i) y n s.1) b) := by
    obtain ⟨C,hC,he⟩ := coefficients p B.toBasis hj hy hpush hx (hξ i) n b
    exact ⟨C,hC,(time_limit l y τ).eventually he⟩
  exact combine hy₀ hc ht h₁ h₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Adjacent
end
