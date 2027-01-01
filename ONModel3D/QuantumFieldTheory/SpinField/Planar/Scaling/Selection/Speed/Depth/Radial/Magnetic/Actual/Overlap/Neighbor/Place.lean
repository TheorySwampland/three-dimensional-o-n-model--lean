module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Neighbor.Match

/-! Adjacent physical windows supply two trials at exactly the same detector coordinate. -/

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
open Selection.Letter.Packet.Field (Model)

variable {Q : FieldLaw 2} {Δ : ℝ} {V : Model Q Δ m A}
    {u : ∀ t, Sampling X (t+1)} {b : Solvers (fun i => chain Z (a i)) S X}
    {ρ : ℝ} {Y : Fields X (fun i => chain Z (a i))} {F : Laws A X S}

local notation "q₂" => index Z (next j)
local notation "S₀" => panel S j
local notation "π₁" => (fun s => min_le_left (S (j s)) (S (next j s)))
local notation "π₂" => (fun s => min_le_right (S (j s)) (S (next j s)))

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 4096 in
theorem place (W : Physical.System ν V g Z D ε L)
    (h : Geometry.Chosen ν V.interior ε κ L g w Z W.N R S a)
    (hz : ∀ i, Lower (Z i) κ) (hh : ∀ i, Homogeneous (Z i))
    (had : Bridge.TracedAdmits ν ε δ)
    (hd : ComparisonData ν V.interior V.U.letter r V.q g Z D ε δ hκ μ w f)
    (z : Jet.Series g R V.U.letter V.interior hκ (q := fun i => chain Z (a i))
      (fun s t => hz (a s+(t+1))) (fun s t => hh (a s+(t+1)))
      D W.sites h.floor u b ρ Y F)
    (hj : Tendsto j l g) (hj' : Tendsto (next j) l g) (hy : PositiveScale l y)
    (hr : window y =o[l] fun s => (R (j s):ℝ))
    (hr' : window y =o[l] fun s => (R (next j s):ℝ))
    (hx : ∀ᶠ s in l, ‖x s‖ ≤ 1) (hn : 0 < n) :
    Inset.RouteTo ν V.interior κ ε L g Z l y q₂ S₀ ∧
    Setting ν δ V.interior V.U.letter l y q₂ S₀ ∧
    ∃ H G T H' G' T',
      Trial V.interior V.U.letter hκ l y (q := q₂) (fun _ => hz _) (fun _ => hh _) S₀ H G T n ∧
      Trial V.interior V.U.letter hκ l y (q := q₂) (fun _ => hz _) (fun _ => hh _) S₀ H' G' T' n ∧
      ∀ᶠ s in l,
        Reverse.center D W.sites (floor h.floor j s) (G (s,0)) =
          Reverse.center D W.sites (floor h.floor j s) (G' (s,0)) ∧
        G (s,0) = (firstRow F R j x y n s).comp (Reverse.lift (π₁ s)) ∧
        G' (s,0) = (secondRow F R j (signal D W.sites h.floor F R j x y n) n s).comp (Reverse.lift (π₂ s)) := by
  have hS := setting h hh hd hj hj' hy hr hr'
  obtain ⟨η,_,_,_,hη,_,_,_,hp,_⟩ := had.strong.admits.1
  exact ⟨route h hz hh hj hj' hy hr hr',hS,
    align z h hj hj' hy hr hr' hx hn hS hp hη (Jet.steps h hh hd.backing.coarse hη)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Neighbor
end
