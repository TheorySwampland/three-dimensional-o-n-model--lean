module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.First

/-! Only the vertical displacement is charged. Every term in the
directional sum can thus be tested against the same one-point
translation shell. The lower terminal point has zero speed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Parallel.Experiment

open Filter QFTInfra.Foundation QFTInfra.CFT
open scoped Topology
open Delete.Exterior.Shell (base)
open QFTInfra.LatticeMaximalCorrelation (incr)
open Stress.Fixed renaming Observable → Probe

variable {ι : Type*} {s : Marks} {t : ℝ} {Z : Experiment ι} {V : Filter (ℝ × ι)}

def rate (s : Marks) : Fin (s.length+2) → ℝ :=
  Parallel.join 1 0 (fun k => 1-base (s.get k).1)

theorem velocity_rate (s : Marks) (k : Fin (s.length+2)) :
    velocity s k = rate s k • axis 2 := by
  cases k using Fin.cases with
  | zero => simp [rate,velocity,Parallel.join]
  | succ k =>
    cases k using Fin.cases with
    | zero => simp [rate,velocity,Parallel.join]
    | succ k => simp [rate,velocity,Parallel.join]

def step (a : ℝ) (n : ℕ) (j : Fin 3) (X : Probe) : Probe :=
  a⁻¹ • incr (Pi.single j (⌊a*n⌋₊:ℤ)) X

def translated (Z : Experiment ι) (s : Marks) (t : ℝ) (k : Fin (s.length+2))
    (z : ℝ × ι) :=
  value (Z.W z.2) (Z.centers s t z.2) (Function.update (Z.letters s z.2) k
    (step z.1 (Z.N z.2) 2 (Z.letters s z.2 k)))

theorem vertical_sum (Z : Experiment ι) (s : Marks) (t : ℝ) (z : ℝ × ι) :
    Z.difference s t z = ∑ k, rate s k * Z.translated s t k z := by
  rw [difference,Walk.differences,← (axes s).symm.sum_comp _,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [speed,Walk.letters,Walk.edge,velocity_rate,axis,Fin.sum_univ_three,
    translated,step,Walk.letter]

theorem limit_vertical {F : Fin (s.length+2) → ℝ}
    (h : ∀ k, rate s k ≠ 0 → Tendsto (Z.translated s t k) V (𝓝 (F k))) :
    Tendsto (Z.difference s t) V (𝓝 (∑ k, rate s k * F k)) := by
  simp_rw [show Z.difference s t = fun z => ∑ k, rate s k * Z.translated s t k z from
    funext (vertical_sum Z s t)]
  refine tendsto_finsetSum Finset.univ fun k _ => ?_
  by_cases hk : rate s k = 0
  · simp only [hk,zero_mul]
    exact tendsto_const_nhds
  exact (h k hk).const_mul _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Parallel.Experiment
end
