module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Small.Label

/-! Moments of the one- and two-label components, deficit-mirror.md, L12. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Small

open Finset

open Table.Partition
open MeasureTheory

variable {B f n g W R k K : ℕ} {ε b : ℝ} {A : Layout B f}
  {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}

open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)
open QuantumFieldTheory.SpinField.Critical (IsSpinSymmetric)

variable {r : Fin n → Fin B}

def fine (A : Layout B f) (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N))
    (R : ℕ) {u : ℕ} (a : Fin u ↪ Fin f) :=
  paired i j ν R A.p (A.V ∘ a) (A.u ∘ a) (A.c ∘ a) (A.H ∘ a)

def coarse (A : Layout B f) (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N))
    (R K : ℕ) (l : Fin B) :=
  layer i j ν R K A.p (A.S l) (A.w l) (A.E l) A.a

variable (h : A.Good g W R k K ε b) (hr : IsReflectionPositiveState ν.toMeasure)
  (hs : IsSpinSymmetric ν)

theorem fine_empty (p : ℤ) (S : Fin 0 → Finset Site) (o : Fin 0 → Site)
    (c : Fin 0 → ℕ) (H : Fin 0 → Site → Site → ℝ) (σ : SpinConfiguration N) :
    paired i j ν R p S o c H σ = 1 := by
  simp [paired, rows, appellAt, Tensor.appell, corrected_eq, wick, Series.mul_empty, power]

include h hr hs

theorem single_coarse (hK : 0 < K) (r : Fin n → Fin B) (e : Fin n) :
    A.block i j ν R K r {.inr e} = 0 := by
  have he := moment (i := i) (j := j) h hr hs r (noneOf f) (oneOf e)
  simp only [labels_eq, map_none, map_one, map_empty, empty_union, map_singleton, expo_single,
    Fintype.prod_unique] at he
  refine he.trans ?_
  simp only [fine_empty, one_mul]
  exact mean_layer hr h.shift hK

theorem single_fine (r : Fin n → Fin B) (e : Fin f) :
    A.block i j ν R K r {.inl e} =
      ∫ σ, fine A i j ν R (oneOf e) σ ∂ν.toMeasure := by
  have he := moment (i := i) (j := j) h hr hs r (oneOf e) (noneOf n)
  simp only [labels_eq, map_none, map_one, map_empty, union_empty, map_singleton,
    expo_single, Fintype.prod_empty, mul_one] at he
  exact he

theorem two_coarse (hK : 0 < K) (r : Fin n → Fin B) {e e' : Fin n} (he : e ≠ e') :
    A.block i j ν R K r {.inr e, .inr e'} =
      ∫ σ, coarse A i j ν R K (r e) σ * coarse A i j ν R K (r e') σ ∂ν.toMeasure := by
  have hm := moment (i := i) (j := j) h hr hs r (noneOf f) (twoOf he)
  have he' : (Sum.inr e : Tag f n) ≠ .inr e' := by simpa
  simp only [labels_eq, map_none, map_two, map_empty, empty_union, map_insert, map_singleton,
    Function.Embedding.inr_apply, expo_pair _ he', single_coarse h hr hs hK, zero_mul, add_zero,
    Fin.prod_univ_two, fine_empty, one_mul] at hm
  exact hm

theorem mixed (hK : 0 < K) (r : Fin n → Fin B) (e : Fin f) (l : Fin n) :
    A.block i j ν R K r {.inl e, .inr l} =
      ∫ σ, fine A i j ν R (oneOf e) σ * coarse A i j ν R K (r l) σ ∂ν.toMeasure := by
  have hm := moment (i := i) (j := j) h hr hs r (oneOf e) (oneOf l)
  have he' : (Sum.inl e : Tag f n) ≠ .inr l := by simp
  simp only [labels_eq, map_one, map_singleton, singleton_union,
    Function.Embedding.inr_apply, Function.Embedding.inl_apply, expo_pair _ he',
    single_coarse h hr hs hK, mul_zero, add_zero, Fintype.prod_unique] at hm
  exact hm

theorem two_fine (r : Fin n → Fin B) {e e' : Fin f} (he : e ≠ e') :
    A.block i j ν R K r {.inl e, .inl e'} =
      (∫ σ, fine A i j ν R (twoOf he) σ ∂ν.toMeasure) -
        (∫ σ, fine A i j ν R (oneOf e) σ ∂ν.toMeasure) *
          ∫ σ, fine A i j ν R (oneOf e') σ ∂ν.toMeasure := by
  have hm := moment (i := i) (j := j) h hr hs r (twoOf he) (noneOf n)
  have he' : (Sum.inl e : Tag f n) ≠ .inl e' := by simpa
  rw [eq_sub_iff_add_eq]
  simp only [labels_eq, map_none, map_two, map_empty, union_empty, map_insert, map_singleton,
    Function.Embedding.inl_apply, expo_pair _ he', single_fine h hr hs,
    Fintype.prod_empty, mul_one] at hm
  exact hm

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Small
end
