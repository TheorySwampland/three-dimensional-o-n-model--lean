module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Posterior
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

/-! Ordinary continuous tests suffice for the real Bayes identities
at the moving law. Its sample is independent of the strong test
space of the reference predictor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Correction

open Reference Reading MeasureTheory Finset
open scoped Classical

namespace Universal

variable {A : Type} [Fintype A] [TopologicalSpace A] [DiscreteTopology A]
    {S V : Finset Site}

def word (S : Finset Site) (x : ↥S → A) : C(Site → A,ℝ) :=
  ⟨(event S x).indicator 1,
    ((isClopen_discrete {x}).preimage (Finset.continuous_restrict S)).continuous_indicator
      continuous_one⟩

omit [Fintype A] in
theorem value (S : Finset Site) (x : ↥S → A) (z : Site → A) :
    word S x z = if S.restrict z = x then 1 else 0 := by
  simp [word,event,Set.indicator]

theorem split (h : S ⊆ V) (x : ↥S → A) :
    word S x = ∑ y : ↥V → A with Reading.project h y = x, word V y := by
  ext z
  rw [ContinuousMap.sum_apply,value]
  simp only [value]
  rw [sum_filter,sum_eq_single_of_mem (V.restrict z) (mem_univ _) ?_]
  · rw [ite_eq_left rfl]
    rfl
  intro y _ hy
  rw [ite_eq_right hy.symm,ite_self]

def tests (A : Type) [Fintype A] [TopologicalSpace A] [DiscreteTopology A] :
    Reading.Tests A C(Site → A,ℝ) where
  one := 1
  word := word
  split _ _ := split

variable [MeasurableSpace A] [BorelSpace A] (q : Letters A)

def sample (hp : ∀ S x, 0 < entries q S x) : Sample (tests A) q where
  embed := ContinuousMap.toLp 2 q.toMeasure ℝ
  positive := hp
  one := by
    apply Lp.ext
    refine (ContinuousMap.coeFn_toLp q.toMeasure _).trans ?_
    refine Filter.EventuallyEq.trans ?_
      (@indicatorConstLp_coeFn _ _ _ 2 q.toMeasure _ _ MeasurableSet.univ
        (measure_ne_top _ _) (1:ℝ)).symm
    exact .of_forall fun _ => (Set.indicator_of_mem (Set.mem_univ _) _).symm
  word S x := by
    apply Lp.ext
    exact (ContinuousMap.coeFn_toLp q.toMeasure _).trans
      (@indicatorConstLp_coeFn _ _ _ 2 q.toMeasure _ _ (measurable_event S x)
        (measure_ne_top _ _) (1:ℝ)).symm

theorem norm (hp : ∀ S x, 0 < entries q S x) : ‖(sample q hp).embed‖ ≤ 1 := by
  refine le_trans (ContinuousMap.toLp_norm_le (𝕜 := ℝ) (p := 2) (E := ℝ) q.toMeasure) ?_
  simp [measureUnivNNReal]

end Universal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Correction
