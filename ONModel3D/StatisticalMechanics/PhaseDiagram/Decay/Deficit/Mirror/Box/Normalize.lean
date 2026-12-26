module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Box.End
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Count.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition.Count

/-! One factor of the signal normalization per label, independently of the block sizes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Box

open Finset

variable {f n : ℕ} {D : Finset (Tag f n)}

open MeasureTheory Table.Partition
open Cumulant.Count (kernel cumulant_scale)
variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {R : ℕ} {π : Finpartition (ends D)}

theorem unit_nonneg (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ) :
    0 ≤ unit i j ν R := by
  unfold unit
  positivity

theorem part_scale (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ)
    (x : Endpoint f n → Site) {P : Finset (Endpoint f n)} (hP : P.Nonempty)
    (hc : ¬ Within group P) :
    part i j ν R x P = kernel i j ν (fun t : ↥P => x t) / √(unit i j ν R) ^ #P := by
  rw [part, cross, Series.cut, ite_eq_left hc, cumul_apply]
  refine (cumulant_scale ν.toMeasure √(unit i j ν R) (fun l => amp i j (x l)) P).trans ?_
  rw [cumulant_block (state ν.toMeasure) (amp i j) x hP]
  rfl

theorem scale {π : Finpartition (ends D)} (hc : ∀ P ∈ π.parts, ¬ Within group P)
    (x : Endpoint f n → Site) :
    ∏ P ∈ π.parts, part i j ν R x P = Block.term i j ν π x / unit i j ν R ^ #D := by
  have he := prod_part π (fun _ => √(unit i j ν R))
  simp only [prod_const, card_ends, pow_mul, Real.sq_sqrt (unit_nonneg i j ν R)] at he
  rw [prod_congr rfl (fun P hP => part_scale i j ν R x (π.nonempty_of_mem_parts hP) (hc P hP)),
    prod_div_distrib, he]
  rfl

theorem scale_zero (hc : ¬ ∀ P ∈ π.parts, ¬ Within group P)
    (x : Endpoint f n → Site) : ∏ P ∈ π.parts, part i j ν R x P = 0 := by
  push Not at hc
  obtain ⟨P, hP, hp⟩ := hc
  exact prod_eq_zero hP (by rw [part, cross, Series.cut, ite_eq_right (not_not_intro hp)])

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Box
end
