module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Window.Fixture
import Mathlib.Tactic.Ring

/-! Each reading splits into a fixed rail and the same moving
half edge. The latter uses only measurements in the chosen belt. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Window

open Set Metric
open Refined.Cell (envelope index algebra sheets)
open Refined.Parity (single)
open Refined.Valuation (four edge)
open UniqueCFT.Entropy.PulseWord.Algebra

variable {ι : Type} [DecidableEq ι] [Fintype ι] {D : ι → Set ℂ} {f : Finset (Finset ι) → ℝ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {x Ω : H} {u a b δ i o : ℝ} {c : ℂ}

def head (P Q R : VonNeumannAlgebra H) (M : Set ℂ → VonNeumannAlgebra H) (x Ω : H) :=
  (Local.rail P Q R x Ω + Corner.Mix.reading (M ∅) x Ω)/2

def front (M : Set ℂ → VonNeumannAlgebra H) (x Ω : H) (c : ℂ) (b i o : ℝ) :=
  head (M (ball c i)) (M (ball c b)) (M (ball c o)) M x Ω

def rear (M : Set ℂ → VonNeumannAlgebra H) (x Ω : H) (c : ℂ) (b i o : ℝ) :=
  head (M (ball c o)).commutant (M (ball c b)).commutant (M (ball c i)).commutant M x Ω

def middle (u : ℝ) (c : ℂ) (b i o a : ℝ) (D : ι → Set ℂ) (f : Finset (Finset ι) → ℝ) :=
  read u a (ball c b) D (Refinement.restrict (index (envelope u) D (ring c i o)) f)

namespace Fixture

variable (w : Fixture M x Ω u c b δ i o a D f)

include w

theorem price (P Q R : VonNeumannAlgebra H) :
    let J := index (envelope u) D
    Local.side (algebra M (envelope u) D)
      (J (ball c b) \ J (ball c i)) (J (ball c o) \ J (ball c b))
      P Q R (sheets u a D) x Ω f =
        head P Q R M x Ω + middle u c b i o a D f := by
  have hm := w.trimmed.toPanel.far
  have he := (Restricted.of_tested w.mesh.tested _).edge_trim hm
    (Cell.index_mono (A := envelope u) (D := D) (ball_subset_ball w.pair.cuts.lower.le (x := c)))
    (Cell.index_mono (A := envelope u) (D := D) (ball_subset_ball w.pair.cuts.upper.le (x := c)))
  have hh : algebra M (envelope u) D ∅ = M ∅ := by simp [algebra,Cell.pack]
  dsimp only
  rw [middle,read,ring,Cell.index_sdiff w.core,he,Local.side,hh,head]
  ring

theorem formula [TopologicalSpace.SeparableSpace H] :
    let z := Reading.value M x Ω u a D f (ball c b)
    z = front M x Ω c b i o + middle u c b i o a D f ∧
    other (M (ball c b)) x Ω z = rear M x Ω c b i o + middle u c b i o a D f := by
  obtain ⟨h,hi,ho⟩ := fixed w.mesh.toMesh w.pair w.scale w.core w.disk w.hull
  have ht := (w.mesh.ordinary.chart.mono w.mesh.chart.net w.mesh.tested.unit
    w.mesh.tested.base.vacuum.unit w.pair.target.inside).indexed w.mesh.chart w.disk
  have hs := Local.readings h w.mesh.tested hi ho ht
  rw [w.core.algebra_eq w.mesh.chart,w.disk.algebra_eq w.mesh.chart,w.hull.algebra_eq w.mesh.chart,
    w.price,w.price] at hs
  exact hs

end Fixture
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Window
end
