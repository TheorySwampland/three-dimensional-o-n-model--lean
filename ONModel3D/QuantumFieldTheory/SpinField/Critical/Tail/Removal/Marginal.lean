module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Pair
public import ONModel3D.StatisticalMechanics.Layer
public import Mathlib.MeasureTheory.Measure.Tilted

/-! Reweight by a positive test of the other copy in the two-layer
argument of continuity/tail.md. The retained copy has the ordinary
one-copy specification. This lets each application of the existing
two-layer theorem keep the correlations with the other copy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Removal

open MeasureTheory StatisticalMechanics
open Layer (Pair)
open scoped ENNReal NNReal Topology

variable {N : ℕ+}

abbrev Projection (N : ℕ+) := C(Pair N, SpinConfiguration N)

abbrev Test (N : ℕ+) := C(SpinConfiguration N, ℝ)

variable (ρ : ProbabilityMeasure (Pair N)) (X Y : Projection N) (F G : Test N)

def pairValue : ℝ := ∫ p, F (X p) * G (Y p) ∂ρ.toMeasure

def OneGibbs (β : ℝ) (ρ : ProbabilityMeasure (Pair N)) (X Y : Projection N) : Prop :=
  ∀ (Λ : Finset Site) (F G : Test N),
    pairValue ρ X Y F G = ∫ p, resample β Λ F (X p) * G (Y p) ∂ρ.toMeasure

def first (N : ℕ+) : Projection N := ⟨_,continuous_fst⟩

def second (N : ℕ+) : Projection N := ⟨_,continuous_snd⟩

theorem value_flip : pairValue ρ Y X G F = pairValue ρ X Y F G := by
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun _ => mul_comm _ _

variable {ρ X Y G} {β : ℝ}

theorem oneGibbs_first (hρ : PairGibbs β ρ) : OneGibbs β ρ (first N) (second N) :=
  hρ.first

theorem oneGibbs_second (hρ : PairGibbs β ρ) : OneGibbs β ρ (second N) (first N) := by
  intro Λ F G
  rw [value_flip]
  exact (hρ.second Λ G F).trans (integral_congr_ae (Filter.Eventually.of_forall fun _ =>
    mul_comm _ _))

def potential (Y : Projection N) (G : Test N) (p : Pair N) :=
  Real.log (G (Y p))

theorem potential_exp (Y : Projection N) (hG : ∀ σ, 0 < G σ) :
    (fun p => Real.exp (potential Y G p)) = fun p => G (Y p) :=
  funext fun _ => Real.exp_log (hG _)

theorem potential_integrable (ρ : ProbabilityMeasure (Pair N)) (Y : Projection N)
    (hG : ∀ σ, 0 < G σ) :
    Integrable (fun p => Real.exp (potential Y G p)) ρ.toMeasure := by
  rw [potential_exp Y hG]
  exact (G.continuous.comp Y.continuous).integrable_of_hasCompactSupport (.of_compactSpace _)

def weightedMarginal (ρ : ProbabilityMeasure (Pair N)) (X Y : Projection N)
    (G : Test N) (hG : ∀ σ, 0 < G σ) : ProbabilityMeasure (SpinConfiguration N) :=
  ProbabilityMeasure.map (⟨ρ.toMeasure.tilted (potential Y G),
    isProbabilityMeasure_tilted (potential_integrable ρ Y hG)⟩ : ProbabilityMeasure (Pair N)) X

theorem weight_pos (ρ : ProbabilityMeasure (Pair N)) (X Y : Projection N)
    (hG : ∀ σ, 0 < G σ) : 0 < pairValue ρ X Y 1 G := by
  have he := integral_exp_pos (potential_integrable ρ Y hG)
  rw [potential_exp Y hG] at he
  simpa only [pairValue,ContinuousMap.one_apply,one_mul] using he

theorem integral_weightedMarginal (ρ : ProbabilityMeasure (Pair N)) (X Y : Projection N)
    (hG : ∀ σ, 0 < G σ) (F : Test N) :
    (∫ σ, F σ ∂(weightedMarginal ρ X Y G hG).toMeasure) =
      pairValue ρ X Y F G / pairValue ρ X Y 1 G := by
  change (∫ σ, F σ ∂(ρ.toMeasure.tilted (potential Y G)).map X) = _
  rw [integral_map X.continuous.measurable.aemeasurable F.continuous.aestronglyMeasurable,
    integral_tilted,potential_exp Y hG,pairValue,pairValue]
  simp only [ContinuousMap.one_apply,one_mul]
  rw [← integral_div]
  apply integral_congr_ae
  filter_upwards with p
  rw [potential,Real.exp_log (hG _),smul_eq_mul,mul_comm,mul_div_assoc]

theorem OneGibbs.weighted (hρ : OneGibbs β ρ X Y) (hG : ∀ σ, 0 < G σ) :
    IsGibbsState β (weightedMarginal ρ X Y G hG) := by
  rw [isGibbsState_iff]
  intro Λ S F
  let H : Test N := ⟨_,continuous_resample β Λ (observe F)⟩
  change (∫ σ, observe F σ ∂(weightedMarginal ρ X Y G hG).toMeasure) =
    ∫ σ, H σ ∂(weightedMarginal ρ X Y G hG).toMeasure
  rw [integral_weightedMarginal,integral_weightedMarginal,hρ Λ (observe F) G]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Removal
end
