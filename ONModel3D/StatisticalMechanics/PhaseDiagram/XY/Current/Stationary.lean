module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Limit
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Divergence

/-! The infinite current inherits translation invariance from the Fourier
moments of the spin state. Conservation is a finite-window constraint at
each site, hence holds simultaneously everywhere in the limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace XY

open scoped ComplexConjugate

namespace Current

variable {β : ℝ} {B : Type} [Fintype B]

def moveBond (x : Site) : LatticeBond ≃ LatticeBond :=
  Equiv.prodCongr (Equiv.addLeft x) (Equiv.refl _)

def moveArrow (x : Site) : LatticeArrow ≃ LatticeArrow :=
  Equiv.prodCongr (moveBond x) (Equiv.refl _)

def shiftCounts (x : Site) (m : Counts) : Counts := m ∘ moveArrow x

theorem measurable_shiftCounts (x : Site) : Measurable (shiftCounts x) :=
  Measurable.of_eval fun a => measurable_pi_apply (moveArrow x a)

theorem shiftCounts_zero (m : Counts) : shiftCounts 0 m = m := by
  funext a
  change m ((0 + a.1.1,a.1.2),a.2) = _
  rw [zero_add]

theorem shiftCounts_add (x y : Site) (m : Counts) :
    shiftCounts x (shiftCounts y m) = shiftCounts (y + x) m := by
  funext a
  change m ((y + (x + a.1.1),a.1.2),a.2) = m (((y + x) + a.1.1,a.1.2),a.2)
  rw [add_assoc]

def arrowValue (a : LatticeArrow) (σ : SpinConfiguration 2) : Circle :=
  let z := point (σ a.1.1) / point (σ (target a.1))
  if a.2 then z else z⁻¹

theorem arrowValue_move (x : Site) (a : LatticeArrow) (σ : SpinConfiguration 2) :
    arrowValue (moveArrow x a) σ = arrowValue a (shift x σ) := by
  have ht : target (moveArrow x a).1 = x + target a.1 :=
    add_assoc x a.1.1 (Pi.single a.1.2 1)
  rw [arrowValue,arrowValue,ht]
  rfl

theorem character_word (j : B ↪ LatticeArrow) (k : B → ℕ) (σ : SpinConfiguration 2) :
    character (word j k) σ = ((∏ i, arrowValue (j i) σ ^ k i : Circle) : ℂ) := by
  unfold character
  congr 1
  rw [word,monomial_apply]
  apply Finset.prod_congr rfl
  intro i _
  let e := liftArrow j (Finset.Subset.refl (sites j)) i
  let y := fun a : ↥(sites j) => point (σ a.val)
  have he : bondCharge (sites j) e.1 y =
      point (σ (j i).1.1) / point (σ (target (j i).1)) :=
    bondCharge_apply e.1 (source_mem j i) (target_mem j i) y
  apply congrArg (· ^ k i)
  change direction (bondCharge (sites j)) e y = _
  rw [direction,arrowValue,show e.2 = (j i).2 from rfl]
  split
  · exact he
  · exact congrArg Inv.inv he

theorem moment_moveArrow {μ : ProbabilityMeasure (SpinConfiguration 2)}
    (ht : IsTranslationInvariant μ) (x : Site) (j : B ↪ LatticeArrow) (k : B → ℕ) :
    moment μ (word (j.trans (moveArrow x).toEmbedding) k) = moment μ (word j k) := by
  have he (σ : SpinConfiguration 2) :
      character (word (j.trans (moveArrow x).toEmbedding) k) σ =
        character (word j k) (shift x σ) := by
    simp only [character_word,Function.Embedding.trans_apply,Equiv.toEmbedding_apply,arrowValue_move]
  have hm := integral_map (μ := μ.toMeasure) (continuous_shift (N := 2) x).measurable.aemeasurable
    (continuous_character (word j k)).aestronglyMeasurable
  rw [show μ.toMeasure.map (shift x) = μ.toMeasure from (ht x).map_eq] at hm
  rw [moment,moment,funext he]
  exact hm.symm

theorem localMass_moveArrow (c : Colour) (hβ : 0 ≤ β) (x : Site)
    (j : B ↪ LatticeArrow) (k : B → ℕ) :
    localMass c β (j.trans (moveArrow x).toEmbedding) k = localMass c β j k := by
  unfold localMass
  apply tsum_congr
  intro n
  rw [moment_moveArrow (state_stationary c hβ)]

theorem limitLaw_stationary (c : Colour) (hβ : 0 ≤ β) (x : Site) :
    MeasurePreserving (shiftCounts x) (limitLaw c hβ).toMeasure (limitLaw c hβ).toMeasure := by
  refine ⟨measurable_shiftCounts x,limitLaw_unique c hβ ?_⟩
  intro S k
  rw [measureReal_def,Measure.map_apply (measurable_shiftCounts x) (measurable_observation _ _)]
  exact (limitLaw_probability c hβ ((arrows S).trans (moveArrow x).toEmbedding) k).trans
    (localMass_moveArrow c hβ x _ k)

theorem tendsto_local_event (c : Colour) (hβ : 0 ≤ β) (S : Finset LatticeArrow)
    (s : Set Counts) (hs : ∀ m n : Counts, (∀ a ∈ S, m a = n a) → (m ∈ s ↔ n ∈ s))
    {ι : Type*} {l : Filter ι} {Ω : ι → Finset Site}
    (hΩ : ∀ T : Finset Site, ∀ᶠ i in l, T ⊆ Ω i) :
    Tendsto (fun i => (volume c hβ (Ω i)).toMeasure.real s) l
      (𝓝 ((limitLaw c hβ).toMeasure.real s)) := by
  have he : sample (arrows S) ⁻¹' (sample (arrows S) '' s) = s := by
    refine Set.Subset.antisymm ?_ (Set.subset_preimage_image _ _)
    rintro n ⟨m,hm,h⟩
    exact (hs m n (fun a ha => congrFun h ⟨a,ha⟩)).mp hm
  simpa only [he] using tendsto_limitLaw c hβ (arrows S) (sample (arrows S) '' s) hΩ

theorem limitLaw_divergence (c : Colour) (hβ : 0 ≤ β) :
    ∀ᵐ m ∂(limitLaw c hβ).toMeasure, ∀ x : Site, divergence m x = 0 := by
  apply ae_all_iff.mpr
  intro x
  let S := incidentBonds {x} ×ˢ (Finset.univ : Finset Bool)
  let s := {m : Counts | ¬ divergence m x = 0}
  have hs (m n : Counts) (h : ∀ a ∈ S, m a = n a) : m ∈ s ↔ n ∈ s := by
    have he := divergence_eq_of_agree x (m := m) (n := n)
      (fun a ha => h a (Finset.mem_product.mpr ⟨ha,Finset.mem_univ _⟩))
    simp only [s,Set.mem_ofPred_eq,he]
  have ht := tendsto_local_event c hβ S s hs (Ω := id) (fun T => eventually_ge_atTop T)
  have hz : ∀ᶠ Λ : Finset Site in atTop, (volume c hβ Λ).toMeasure.real s = 0 := by
    filter_upwards [eventually_ge_atTop ({x} : Finset Site)] with Λ h
    exact (measureReal_eq_zero_iff).mpr (ae_iff.mp
      (volume_divergence c hβ (h (Finset.mem_singleton_self x))))
  exact ae_iff.mpr ((measureReal_eq_zero_iff).mp
    (tendsto_nhds_unique_of_eventuallyEq ht tendsto_const_nhds hz))

end Current

end XY

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
