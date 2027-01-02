module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Subchart.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Window.Price
import Mathlib.Tactic.Linarith

/-! The local edge on a smaller chart is a genuine measurement
in the original envelope. Its grid, primitive, and supporting belt
are all on that larger chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Subchart

open Set Metric
open Refined.Cell (tile algebra pack index Resolves Fine)
open Refined.Transverse (Circles)

variable {ι : Type} [DecidableEq ι] [Fintype ι] {D : ι → Set ℂ}
    {A V E T : Set ℂ} {r b u : ℝ} {j : Finset ι} {S : Finset (Finset ι)}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {x Ω : H}
    {f : Finset (Finset ι) → ℝ}

open Refined.Cell (envelope grid wide sheets)
open Refined.Refinement (restrict ignores_restrict)

structure Display (M : Set ℂ → VonNeumannAlgebra H) (Ω : H) (u b : ℝ) (D : ι → Set ℂ) : Prop where
  chart : Cell.Chart M (envelope u) D
  ratio : u ∈ Ioo (1:ℝ) 2
  step : 0 < b
  small : 24*b ≤ 1
  radial : Section.Radials (envelope u) D b
  circles : ∀ i, Circles (frontier (D i))
  tiles : Fine (tile (envelope u) D) (b/8/4)
  bounded : Parity.Bounded (algebra M (envelope u) D) Ω

namespace Display

local notation "A₀" => envelope u
local notation "D₀" => clip V D
local notation "L" => tile V D₀
local notation "G" => tile A₀ D

variable (a : Display M Ω u b D)
include a

theorem fine : Fine G (b/8) :=
  fun i z hz w hw => (a.tiles i z hz w hw).trans (by linarith only [a.step])

theorem gap : ∀ i j, (grid G b).separated i j → Cell.apart G (3*(b/8)) i j :=
  fun _ _ => Cell.grid_far a.step (by linarith only [a.step]) a.fine

theorem measurement (h : Resolves A₀ D V) (ha : Resolves A₀ D E)
    (ht : Resolves A₀ D T) (hi : T ⊆ V) (hg : Cap.Margin E T b)
    (k : Parity.Tested (algebra M V D₀) x Ω (Cell.apart L (3*(b/8))) f) :
    Window.Measurement M x Ω u b E T D (restrict (index A₀ D T) f) :=
  ⟨⟨a.chart,a.ratio,a.step,a.small,a.fine,a.radial,ha,ht,hg,
    (local_test h a.bounded k (Cell.index_mono hi)).trim,ignores_restrict _ _⟩,a.circles,a.tiles⟩

variable {I O : Set ℂ}

theorem read (h : Resolves A₀ D V) (hi : I ⊆ E) (ho : E ⊆ O) (hv : O ⊆ V)
    (d : Resolves A₀ D I)
    (k : Parity.Tested (algebra M V D₀) x Ω (Cell.apart L (3*(b/8))) f) :
    let J := index A₀ D
    Window.read u b E D (restrict (J (O \ closure I)) f) =
      Valuation.four ((grid L b).energy f) ∅ (J E \ J I) (J O \ J E) / 2 := by
  dsimp only [Window.read,sheets]
  rw [Cell.index_sdiff d]
  exact congrArg (· / 2) (trim h (Cell.index_mono hi) (Cell.index_mono ho)
    (Cell.index_mono hv) a.bounded k a.gap)

end Display

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Subchart
end
