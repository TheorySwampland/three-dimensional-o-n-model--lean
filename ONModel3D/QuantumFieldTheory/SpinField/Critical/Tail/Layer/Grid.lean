module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Layer.Reflection
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Layer.Blocks

/-! Square blocks in the two transverse directions of a periodic cube.
The shared origin puts one representative of each residue in a centered
interval of length 2^(k+2). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Layer

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open scoped Topology InnerProductSpace

abbrev Cell (Q : ℕ) := Fin Q × Fin Q

abbrev Patch (N : ℕ+) (Q : ℕ) := Cell Q → Spin N × Spin N

variable {N : ℕ+} {Q : ℕ}

def origin (k Q d : ℕ) (z : ZMod (2^(k+2))) (j : Fin (d*d)) : Site :=
  let p : Fin d × Fin d := finProdFinEquiv.symm j
  ![(z.val : ℤ) - 2^(k+1),(p.1.val : ℤ) * Q - 2^(k+1),(p.2.val : ℤ) * Q - 2^(k+1)]

def offset (x : Cell Q) : Site := ![0,(x.1.val : ℤ),(x.2.val : ℤ)]

def read (Q : ℕ) (a : Site) (p : Pair N) : Patch N Q :=
  fun i => (p.1 (a + offset i),p.2 (a + offset i))

theorem continuous_read (N : ℕ+) (Q : ℕ) (a : Site) : Continuous (read (N := N) Q a) :=
  continuous_pi fun i => ((continuous_apply (a + offset i)).comp continuous_fst).prodMk
    ((continuous_apply (a + offset i)).comp continuous_snd)

def cross (β : ℝ) (x y : Patch N Q) : ℝ :=
  Real.exp (β * ∑ i, (⟪(x i).1.val,(y i).1.val⟫_ℝ + ⟪(x i).2.val,(y i).2.val⟫_ℝ))

theorem cross_pos (β : ℝ) (x y : Patch N Q) : 0 < cross β x y := Real.exp_pos _

theorem continuous_cross (N : ℕ+) (Q : ℕ) (β : ℝ) :
    Continuous (Function.uncurry (cross (N := N) (Q := Q) β)) := by
  have h₁ (i : Cell Q) : Continuous fun x : Patch N Q => (x i).1.val :=
    continuous_subtypeVal.comp (continuous_apply i).fst
  have h₂ (i : Cell Q) : Continuous fun x : Patch N Q => (x i).2.val :=
    continuous_subtypeVal.comp (continuous_apply i).snd
  exact (continuous_const.mul (continuous_finsetSum _ fun i _ =>
    (((h₁ i).comp continuous_fst).inner (𝕜 := ℝ) ((h₁ i).comp continuous_snd)).add
      (((h₂ i).comp continuous_fst).inner (𝕜 := ℝ) ((h₂ i).comp continuous_snd)))).rexp

def BlockBound (k d : ℕ) (β : ℝ) (W : Patch N Q → Patch N Q → ℝ) (c : ℝ) : Prop :=
  ∀ {X : Type} [MeasurableSpace X] [TopologicalSpace X] [SecondCountableTopology X]
    [CompactSpace X] [OpensMeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (U : X → ℝ) (R : X → Fin (d*d) → Patch N Q),
    Continuous U → (∀ x, 0 ≤ U x) → Continuous R →
    periodicIntegral μ (2^(k+2)) U R (fun x y => cross β x y * W x y) ≤
      c * periodicIntegral μ (2^(k+2)) U R (cross β)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Layer
end
