module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Neighbor.Both

/-! Restriction preserves both uncut rows on the detector sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Neighbor

open Filter Reference MeasureTheory Asymptotics
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report (layers)
open Chain.Scale.Report.Gain.Carrier.Spin.Run (chain)
open Meet (PositiveScale window depth)
open Residual (slice slot after)
open scoped Classical

local notation "Time" => ℕ × ℤ
local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A]
    {m N L : ℕ} {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {ν : ProbabilityMeasure Ω} {ε κ δ η : ℝ} {l g : Filter ℕ}
    {y w : ℕ → ℝ} {R S a j : ℕ → ℕ} {Z : ℕ → Letters A}
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Chain.Scale.Report.Gain.Joining.Passage (ComparisonData)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Chain.Scale.Report.Gain.Carrier.Balance (Schedule)
open Chain.Scale.Report.Gain.Carrier.Tier (Symmetric)
open Actual.Update (Layers)
open Jet (Fields Laws Solvers)
open Word.Arm (Sampling)

variable [Nonempty A] {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {r : Route A (Word A m)} {β : Group3 →* Equiv.Perm A} {μ : Schedule}
    {D : Detector A X} {hκ : 0 < κ} {f : ℕ → Layers A} {v : Letters A}
    {n : ℕ} {x : ℕ → X}
open Actual.Update.Ring (Step)
open Finset

variable {hz : ∀ i, Lower (Z i) κ} {hh : ∀ i, Homogeneous (Z i)}
    {u : ∀ t, Sampling X (t+1)} {b : Solvers (fun i => chain Z (a i)) S X}
    {ρ : ℝ} {Y : Fields X (fun i => chain Z (a i))} {F : Laws A X S}
    {hN : D.sites ⊆ box N} {hs : ∀ s, N ≤ S s}

local notation "q₁" => index Z j
local notation "q₂" => index Z (next j)
local notation "S₀" => panel S j
local notation "π₁" => (fun s => min_le_left (S (j s)) (S (next j s)))
local notation "π₂" => (fun s => min_le_right (S (j s)) (S (next j s)))
local notation "ξ" => signal D hN hs F R j x y n

variable (z : Jet.Series g R β hc hκ (q := fun i => chain Z (a i))
      (fun s t => hz (a s+(t+1))) (fun s t => hh (a s+(t+1)))
      D hN hs u b ρ Y F)

set_option maxHeartbeats 1200000 in
omit [Nonempty A] [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A] in
theorem lift_center {M M' : ℕ} (h : N ≤ M) (h' : M ≤ M') (G : Reverse.Row A M') :
    Reverse.center D hN h (G.comp (Reverse.lift h')) =
      Reverse.center D hN (h.trans h') G := rfl

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 4096 in
include z in
theorem align
    (h : Geometry.Chosen ν hc ε κ L g w Z N R S a)
    (hj : Tendsto j l g) (hj' : Tendsto (next j) l g) (hy : PositiveScale l y)
    (hr : window y =o[l] fun s => (R (j s):ℝ))
    (hr' : window y =o[l] fun s => (R (next j s):ℝ))
    (hx : ∀ᶠ s in l, ‖x s‖ ≤ 1) (hn : 0 < n)
    (hS : Setting ν δ hc β l y q₂ S₀)
    (hp : Update.Ring.Physical ν η) (hη : δ ≤ η)
    (ht : ∀ᶠ s in g, ∀ i < 2*R s, Step ν hc (chain Z (a s) i) (chain Z (a s) (i+1)) η) :
    ∃ H G T H' G' T',
      Trial hc β hκ l y (q := q₂) (fun _ => hz _) (fun _ => hh _) S₀ H G T n ∧
      Trial hc β hκ l y (q := q₂) (fun _ => hz _) (fun _ => hh _) S₀ H' G' T' n ∧
      ∀ᶠ s in l,
        Reverse.center D hN (floor hs j s) (G (s,0)) =
          Reverse.center D hN (floor hs j s) (G' (s,0)) ∧
        G (s,0) = (firstRow F R j x y n s).comp (Reverse.lift (π₁ s)) ∧
        G' (s,0) = (secondRow F R j ξ n s).comp (Reverse.lift (π₂ s)) := by
  obtain ⟨⟨U,T,u₀⟩,⟨V,T',v₀⟩⟩ := both z h hj hj' hy hr hr' hx hn hS hp hη ht
  refine ⟨U,_,T,V,_,T',u₀,v₀,?_⟩
  filter_upwards [second_exact z ξ hy hj' hn] with s he
  have hu := first_exact z j x y n s
  simp only [crop,hu,he.1,lift_center,he.2]
  exact ⟨rfl,rfl,rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Neighbor
end
