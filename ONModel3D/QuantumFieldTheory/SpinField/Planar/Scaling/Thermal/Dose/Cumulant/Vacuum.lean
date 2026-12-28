module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Forest
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition.Mean

/-! The finite-order vacuum counterterm of the true bond table.
Labels, including labels at repeated positions, are distinct. All
cumulants up to the cutoff are removed before summing positions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Cumulant

open StatisticalMechanics.PhaseDiagram (LatticeBond)
open StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition
open Forest MeasureTheory

variable {I J : Type} [DecidableEq I] [DecidableEq J] {n K M R : ℕ}
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {T : ℕ → ℝ}
  {x : I → LatticeBond} {B : Finset I}

def mean (ν : ProbabilityMeasure (SpinConfiguration 2)) (F : SpinConfiguration 2 → ℝ) : ℝ :=
  ∫ σ, F σ ∂ν.toMeasure

theorem mean_one (ν : ProbabilityMeasure (SpinConfiguration 2)) :
    mean ν (fun _ => 1) = 1 := by simp [mean]

/-- A cumulant of actual, compactly supported thermal insertions. -/
def block (ν : ProbabilityMeasure (SpinConfiguration 2)) (T : ℕ → ℝ)
    (M R : ℕ) (x : I → LatticeBond) : Series I ℝ :=
  cumul (mean ν) (fun i => thermal ν T M R (x i))

/-- The first cumulant is zero. -/
theorem thermal_center (ν : ProbabilityMeasure (SpinConfiguration 2)) (T : ℕ → ℝ)
    (M R : ℕ) (e : LatticeBond) : mean ν (thermal ν T M R e) = 0 := by
  unfold mean thermal
  split
  · rw [integral_const_mul, integral_div, integral_sub (integrable_const _)
      ((StatisticalMechanics.PhaseDiagram.bondValue 2 e).continuous.integrable_of_hasCompactSupport
        (.of_compactSpace _))]
    simp [StatisticalMechanics.PhaseDiagram.readings]
  · simp

def truncate (K : ℕ) (k : Series I ℝ) : Series I ℝ :=
  Series.cut (fun A : Finset I => A.card ≤ K) k

/-- Each coefficient is a finite sum over partitions into blocks of
order at most K. -/
def vacuum (ν : ProbabilityMeasure (SpinConfiguration 2)) (T : ℕ → ℝ)
    (M R K : ℕ) : Vacuum :=
  fun _ x => expo (-truncate K (block ν T M R x)) Finset.univ

theorem vacuum_empty (ν : ProbabilityMeasure (SpinConfiguration 2)) (T : ℕ → ℝ)
    (M R K : ℕ) (x : Fin 0 → LatticeBond) : vacuum ν T M R K 0 x = 1 := by
  rw [vacuum, Finset.univ_eq_empty, expo_empty]

theorem vacuum_map (K : ℕ) (φ : J ↪ I) (A : Finset J) :
    expo (-truncate K (block ν T M R x)) (A.map φ) =
      expo (-truncate K (block ν T M R (x ∘ φ))) A := by
  refine (congrFun (pull_expo φ _) A).trans (expo_congr fun S _ hs => ?_)
  simp only [pull, Series.neg_apply, truncate, Series.cut, Finset.card_map, block,
    cumul_apply, cumulant_map (mean ν) φ _ hs]
  rfl

theorem vacuum_select (K : ℕ) (x : I → LatticeBond) (s : Finset I) :
    vacuum ν T M R K s.card (select s x) = expo (-truncate K (block ν T M R x)) s := by
  let φ : Fin s.card ↪ I := s.equivFin.symm.toEmbedding.trans (.subtype (· ∈ s))
  have hm : Finset.univ.map φ = s := by
    rw [show φ = _ from rfl, ← Finset.map_map, Finset.map_univ_equiv]
    exact map_block s
  exact (vacuum_map (ν := ν) (T := T) (M := M) (R := R) (x := x) K φ Finset.univ).symm.trans
    (congrArg _ hm)

def corrected (ν : ProbabilityMeasure (SpinConfiguration 2)) (T : ℕ → ℝ)
    (M R K : ℕ) (x : I → LatticeBond) (B : Finset I) (σ : SpinConfiguration 2) : ℝ :=
  wick (truncate K (block ν T M R x)) (fun i => thermal ν T M R (x i) σ) B

theorem word_corrected (K : ℕ) (x : Fin n → LatticeBond) (σ : SpinConfiguration 2) :
    word (vacuum ν T M R K) (fun e => thermal ν T M R e σ) n x =
      corrected ν T M R K x Finset.univ σ := by
  rw [corrected,wick,mul_comm,Series.mul_apply,word]
  exact Finset.sum_congr rfl fun s _ => by
    rw [vacuum_select, ← Finset.compl_eq_univ_sdiff]
    rfl

theorem continuous_corrected (ν : ProbabilityMeasure (SpinConfiguration 2))
    (T : ℕ → ℝ) (M R K : ℕ) (x : I → LatticeBond) (B : Finset I) :
    Continuous (corrected ν T M R K x B) := by
  unfold corrected wick
  simp only [Series.mul_apply,power]
  exact continuous_finsetSum _ fun _ _ => (continuous_finsetProd _ fun _ _ =>
    continuous_thermal ν T M R _).mul continuous_const

theorem mean_corrected (hB : B.Nonempty) (hle : B.card ≤ K) :
    mean ν (corrected ν T M R K x B) = 0 := by
  let f := fun i => thermal ν T M R (x i)
  have hl : Linear (mean ν) f := by
    intro s c
    have hi (S : Finset I) : Integrable (fun σ => ∏ i ∈ S, f i σ) ν.toMeasure :=
      (continuous_finsetProd _ fun _ _ => continuous_thermal ν T M R _).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    unfold mean
    rw [integral_finsetSum _ fun S _ => (hi S).mul_const _]
    exact Finset.sum_congr rfl fun _ _ => integral_mul_const _ _
  refine Eq.trans (congrArg (mean ν) (funext fun σ => ?_)) (mean_zero hl (mean_one ν) hB)
  exact wick_congr _ fun A hA _ => ite_eq_left ((Finset.card_le_card hA).trans hle)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Cumulant
end
