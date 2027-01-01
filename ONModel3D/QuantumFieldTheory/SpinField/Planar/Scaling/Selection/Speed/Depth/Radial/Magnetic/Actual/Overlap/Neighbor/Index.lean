module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Neighbor.Position
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Bridge.Window

/-! Center the first and second panels on consecutive sites. -/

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

def index (Z : ℕ → Letters A) (j : ℕ → ℕ) (i : Time) :=
  layers Z (j i.1) i.2

def next (j : ℕ → ℕ) (s : ℕ) := j s+1

def panel (S j : ℕ → ℕ) (s : ℕ) := min (S (j s)) (S (next j s))

omit [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [BorelSpace A] in
theorem index_step (Z : ℕ → Letters A) (j : ℕ → ℕ) :
    index Z j ∘ after = index Z (next j) := by
  funext i
  change Z (((j i.1:ℤ)+(i.2+1)).toNat) = Z ((((j i.1+1:ℕ):ℤ)+i.2).toNat)
  apply congrArg Z
  omega

theorem floor (h : ∀ i, N ≤ S i) (j : ℕ → ℕ) (s : ℕ) :
    N ≤ panel S j s := le_min (h _) (h _)

variable {X : Type} [NormedAddCommGroup X] {x : ℕ → X}

theorem position (h : Geometry.Chosen ν hc ε κ L g w Z N R S a)
    (hj : Tendsto j l g) (hy : PositiveScale l y)
    (hr : window y =o[l] fun s => (R (j s):ℝ)) (hx : ∀ᶠ s in l, ‖x s‖ ≤ 1) :
    Position l g y R j (index Z j) (fun i => chain Z (a i)) x := by
  refine ⟨hy,hj,hr,hx,fun B _ => ?_⟩
  filter_upwards [Residual.inside hy hr B,(Residual.time_limit l y B).eventually
    (hj.eventually h.positions)] with s hs hp
  have := hs.eq
  change Z (((j s.1:ℤ)+s.2).toNat) = Z (a (j s.1)+(slot R j s+1))
  apply congrArg Z
  omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Neighbor
end
