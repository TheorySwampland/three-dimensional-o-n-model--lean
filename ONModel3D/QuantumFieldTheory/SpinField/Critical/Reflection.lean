module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Word
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The full labelled reflection form is a single lattice square. The
only positivity input is for continuous real readings of finitely many
strictly positive-time spins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Filter QFTInfra.Foundation QFTInfra.OsterwalderSchraderAxiom
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeTimeReflection)
open scoped Topology

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {a : ℕ → Spacing} {M : MomentFamily N} {L : Filter (ℕ × ℕ)}

def ReadsPositiveTime {E : Type} (r : ℕ) (A : SpinConfiguration N → E) : Prop :=
  ∀ σ τ, (∀ x ∈ box r, 0 < x 0 → σ x = τ x) → A σ = A τ

def HasTimeReflection (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∀ (r : ℕ) (A : SpinConfiguration N → ℝ), Continuous A → ReadsPositiveTime r A →
    0 ≤ ∫ σ, A (σ ∘ latticeTimeReflection) * A σ ∂ν.toMeasure

theorem continuous_reflectConfig (N : ℕ+) :
    Continuous fun σ : SpinConfiguration N => σ ∘ latticeTimeReflection :=
  continuous_pi fun x => continuous_apply (latticeTimeReflection x)

theorem HasTimeReflection.complex (h : HasTimeReflection ν) (hc : HasCubicSymmetry ν)
    (r : ℕ) (A : SpinConfiguration N → ℂ) (hA : Continuous A) (hr : ReadsPositiveTime r A) :
    let q := ∫ σ, starRingEnd ℂ (A (σ ∘ latticeTimeReflection)) * A σ ∂ν.toMeasure
    q.im = 0 ∧ 0 ≤ q.re := by
  let R (σ : SpinConfiguration N) := σ ∘ latticeTimeReflection
  let G (σ : SpinConfiguration N) := starRingEnd ℂ (A (R σ)) * A σ
  have hR : Continuous R := continuous_reflectConfig N
  have hG : Continuous G := (Complex.continuous_conj.comp (hA.comp hR)).mul hA
  have h2 (σ) : R (R σ) = σ := funext fun x => congrArg σ (reflect_site_twice x)
  change (∫ σ, G σ ∂ν.toMeasure).im = 0 ∧ 0 ≤ (∫ σ, G σ ∂ν.toMeasure).re
  constructor
  · apply Complex.conj_eq_iff_im.mp
    rw [← integral_conj]
    have hi := integral_map hc.reflect.aemeasurable hG.aestronglyMeasurable
    rw [hc.reflect.map_eq] at hi
    refine Eq.trans ?_ hi.symm
    apply integral_congr_ae
    filter_upwards with σ
    change starRingEnd ℂ (G σ) = G (R σ)
    unfold G
    rw [h2, map_mul, starRingEnd_self_apply, mul_comm]
  · let P (σ : SpinConfiguration N) := (A (R σ)).re * (A σ).re
    let Q (σ : SpinConfiguration N) := (A (R σ)).im * (A σ).im
    have hAr : Continuous fun σ => (A σ).re := Complex.continuous_re.comp hA
    have hAi : Continuous fun σ => (A σ).im := Complex.continuous_im.comp hA
    have hP : Continuous P := (hAr.comp hR).mul hAr
    have hQ : Continuous Q := (hAi.comp hR).mul hAi
    have hp : 0 ≤ ∫ σ, P σ ∂ν.toMeasure :=
      h r _ hAr (fun σ τ he => congrArg Complex.re (hr σ τ he))
    have hq : 0 ≤ ∫ σ, Q σ ∂ν.toMeasure :=
      h r _ hAi (fun σ τ he => congrArg Complex.im (hr σ τ he))
    have he (σ) : RCLike.re (G σ) = P σ + Q σ := by
      change (G σ).re = _
      simp [G,P,Q,Complex.mul_re]
    change 0 ≤ RCLike.re (∫ σ, G σ ∂ν.toMeasure)
    rw [← integral_re (hG.integrable_of_hasCompactSupport (.of_compactSpace _))]
    simp_rw [he]
    rw [integral_add (hP.integrable_of_hasCompactSupport (.of_compactSpace _))
      (hQ.integrable_of_hasCompactSupport (.of_compactSpace _))]
    exact add_nonneg hp hq

/-- Cross terms include different degrees, different labels and the
empty word. Every term is evaluated on the original spin law. -/
theorem reflected_form_nonneg (hr : HasTimeReflection ν) (hc : HasCubicSymmetry ν)
    (b : Spacing) (r k : ℕ) (n : Fin k → ℕ) (l : (i : Fin k) → Fin (n i) → Fin N)
    (f : (i : Fin k) → Test 2 (n i))
    (hf : ∀ i, tsupport ⇑(f i) ⊆ orderedPositiveTimeRegion 2 (n i))
    (h : (i j : Fin k) → Test 2 (n i + n j))
    (hh : ∀ i j, OSTensorRelation (f i) (f j) (h i j)) :
    let q := ∑ i, ∑ j, jointSum ν b (box r) (Fin.append (l i) (l j)) (h i j)
    q.im = 0 ∧ 0 ≤ q.re := by
  let A (σ : SpinConfiguration N) := ∑ i, word ν b r (l i) (f i) σ
  have ha : Continuous A := continuous_finsetSum _ fun i _ => continuous_word _ _ _ _ _
  have hdep : ReadsPositiveTime r A := fun σ τ he =>
    Finset.sum_congr rfl fun i _ => word_depends ν b r (l i) (hf i) he
  let B (i j : Fin k) := word ν b r (Fin.append (l i) (l j)) (h i j)
  have hi (i j) : Integrable (B i j) ν.toMeasure :=
    (continuous_word _ _ _ _ _).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hB (σ) : starRingEnd ℂ (A (σ ∘ latticeTimeReflection)) * A σ =
      ∑ i, ∑ j, B i j σ := by
    unfold A
    rw [map_sum, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      (word_tensor ν b r (l i) (l j) (hh i j) σ).symm
  have he : (∫ σ, starRingEnd ℂ (A (σ ∘ latticeTimeReflection)) * A σ ∂ν.toMeasure) =
      ∑ i, ∑ j, jointSum ν b (box r) (Fin.append (l i) (l j)) (h i j) := by
    simp_rw [hB]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum _ (fun j _ => hi i j)]
    exact Finset.sum_congr rfl fun j _ => integral_word _ _ _ _ _
  have hp := hr.complex hc r A ha hdep
  dsimp only at hp ⊢
  rwa [he] at hp

theorem JointConvergence.positive (hM : JointConvergence ν a M L)
    (hr : HasTimeReflection ν) (hc : HasCubicSymmetry ν) :
    JointReflectionPositive M := by
  have := hM.neBot
  intro k n l f hf h hh
  let q (p : ℕ × ℕ) :=
    ∑ i, ∑ j, jointSum ν (a p.1) (box p.2) (Fin.append (l i) (l j)) (h i j)
  have hq : Tendsto q L (𝓝 (∑ i, ∑ j, M (n i+n j) (Fin.append (l i) (l j)) (h i j))) :=
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => hM.tendsto _ _ _
  have hp (p) : (q p).im = 0 ∧ 0 ≤ (q p).re :=
    reflected_form_nonneg hr hc _ _ k n l f hf h hh
  exact ⟨tendsto_nhds_unique_of_eventuallyEq (Complex.continuous_im.continuousAt.tendsto.comp hq)
    tendsto_const_nhds (Eventually.of_forall fun p => (hp p).1),
    ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp hq)
      (Eventually.of_forall fun p => (hp p).2)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
