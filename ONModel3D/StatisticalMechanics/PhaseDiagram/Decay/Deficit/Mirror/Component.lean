module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Endpoint
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Factor

/-! The weighted coefficient of a connected set of labels, deficit-mirror.md, L3.2. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror

open Finset

open MeasureTheory
open Table.Partition
open QuantumFieldTheory.SpinField.Critical (IsSpinSymmetric)

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {R f n : ℕ} {p : ℤ}

/-- A pair of sites and the index of their common translation. The index vanishes
on the fine labels. -/
abbrev Mark := Site × Site × ℤ

/-- Positions of the two actual endpoints. -/
def place (p : ℤ) (w : Fin n → ℕ) (z : Tag f n → Mark) (r : Endpoint f n) : Site :=
  let y := z r.1
  let x := if r.2 then y.1 else reflect p y.2.1
  r.1.elim (fun _ => x) fun l => slide (8*w l*y.2.2) x

/-- Connected terms for one choice of positions. -/
def connected (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ)
    (p : ℤ) (w : Fin n → ℕ) (z : Tag f n → Mark) : Series (Tag f n) ℝ :=
  linked Prod.fst (part i j ν R (place p w z))

theorem part_congr {x y : Endpoint f n → Site} {A : Finset (Endpoint f n)}
    (h : ∀ z ∈ A, x z = y z) : part i j ν R x A = part i j ν R y A := by
  rw [part, part, cross, cross, Series.cut, Series.cut]
  split
  · exact Cumulant.cum_congr (μ := ν.toMeasure)
      (G := fun z => signalAt i j ν R (x z)) (G' := fun z => signalAt i j ν R (y z))
      fun z hz => by rw [h z hz]
  · rfl

theorem connected_uses (w : Fin n → ℕ) :
    UsesLabels (connected (f := f) i j ν R p w) := by
  classical
  intro A x y h
  unfold connected linked
  refine sum_congr rfl fun π _ => ?_
  split
  · refine prod_congr rfl fun B hB => part_congr fun r hr => ?_
    have he : x r.1 = y r.1 := h r.1 (mem_over.1 (π.subset hB hr))
    simp only [place, he]
  · rfl

/-- The connected coefficient including sums over the two positions and the translation. -/
def contribution (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ)
    (p : ℤ) (w : Fin n → ℕ) (U : Tag f n → Finset Mark) (c : Tag f n → Mark → ℝ) :
    Series (Tag f n) ℝ := weighted U c (connected i j ν R p w)

/-- The observable summed independently at each label. -/
def experiment (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ)
    (p : ℤ) (w : Fin n → ℕ) (U : Tag f n → Finset Mark) (c : Tag f n → Mark → ℝ)
    (σ : SpinConfiguration N) : ℝ :=
  ∑ z ∈ Fintype.piFinset U, (∏ l, c l (z l)) * observable i j ν R (place p w z) σ

theorem experiment_continuous (w : Fin n → ℕ) (U : Tag f n → Finset Mark)
    (c : Tag f n → Mark → ℝ) : Continuous (experiment i j ν R p w U c) := by
  unfold experiment
  exact continuous_finsetSum _ fun z _ =>
    (observable_continuous (i := i) (j := j) (ν := ν) (R := R) (place p w z)).const_mul _

theorem experiment_mean (hs : IsSpinSymmetric ν) (w : Fin n → ℕ) (U : Tag f n → Finset Mark)
    (c : Tag f n → Mark → ℝ) :
    ∫ σ, experiment i j ν R p w U c σ ∂ν.toMeasure =
      expo (contribution i j ν R p w U c) univ := by
  rw [contribution, ← weighted_expo (connected_uses w), weighted, sample_univ]
  unfold experiment
  refine (integral_finsetSum _ ?_).trans (sum_congr rfl fun z _ => ?_)
  · intro z _
    exact ((observable_continuous (i := i) (j := j) (ν := ν) (R := R) (place p w z)).const_mul
      _).integrable_of_hasCompactSupport (.of_compactSpace _)
  · rw [integral_const_mul, observable_linked hs]
    rfl

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror
end
