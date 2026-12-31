module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Belt.Region
import Mathlib.Tactic.Ring

/-! A symmetric disk measurement at one mesh scale. The global
piece consists only of the three measured gaps and the disk costs.
The remaining primitive is evaluated on the inner and outer strips. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap

open Set Metric
open Refined.Cell (envelope Resolves index algebra sheets)
open Refined.Reading (Mesh)
open Refined.Valuation (four)
open Corner.Mix (reading)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {D : ι → Set ℂ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {c : ℂ} {x Ω : H}
    {κ a b i o : ℝ} {f : Finset (Finset ι) → ℝ}

namespace Belt

def strips (κ : ℝ) (c : ℂ) (b i o : ℝ) (D : ι → Set ℂ) (g : Finset (Finset ι) → ℝ) :=
  let J := index (envelope κ) D
  four g ∅ (J (ball c b) \ J (ball c i)) (J (ball c o) \ J (ball c b))

def globalPart (M : Set ℂ → VonNeumannAlgebra H) (x Ω : H) (c : ℂ) (b i o : ℝ) :=
  anchor x Ω (M (ball c i)) (M (ball c b)) (M (ball c o))

def total (M : Set ℂ → VonNeumannAlgebra H) (x Ω : H) (κ : ℝ) (c : ℂ) (b a i o : ℝ)
    (D : ι → Set ℂ) (f : Finset (Finset ι) → ℝ) :=
  globalPart M x Ω c b i o +
    strips κ c b i o D ((sheets κ a D).energy f - Parity.cost (algebra M (envelope κ) D) x Ω)

def part (B : VonNeumannAlgebra H) (x Ω : H) (u : ℝ) :=
  (u + Corner.Mix.reading B x Ω - Corner.Mix.reading B.commutant x Ω) / 2

theorem part_sum (B : VonNeumannAlgebra H) (x Ω : H) (y : ℝ) :
    part B x Ω (y + other B x Ω y) = y := by
  unfold part other
  ring

end Belt

namespace Pair


variable [TopologicalSpace.SeparableSpace H] (h : Pair M κ c b a i o)
    (m : Mesh M x Ω κ a D f)
    (d : Resolves (envelope κ) D (ball c i)) (e : Resolves (envelope κ) D (ball c b))
    (u : Resolves (envelope κ) D (ball c o))

include h m d e u

theorem sum :
    let v := Reading.value M x Ω κ a D f (ball c b)
    v + other (M (ball c b)) x Ω v = Belt.total M x Ω κ c b a i o D f := by
  have g := h.nested m d e u
  obtain ⟨hi,ho⟩ := h.far m d e u
  have hf := (m.ordinary.chart.mono m.chart.net m.tested.unit m.tested.base.vacuum.unit
    h.target.inside).indexed m.chart e
  obtain ⟨hx,hv⟩ := g.paid m.tested hi ho hf
  have ht := g.sum m.tested hi ho hx hv
  dsimp only at ht
  rw [d.algebra_eq m.chart,e.algebra_eq m.chart,u.algebra_eq m.chart] at ht
  exact ht

theorem value :
    Reading.value M x Ω κ a D f (ball c b) =
      Belt.part (M (ball c b)) x Ω (Belt.total M x Ω κ c b a i o D f) := by
  rw [← h.sum m d e u,Belt.part_sum]

end Pair
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap
end
