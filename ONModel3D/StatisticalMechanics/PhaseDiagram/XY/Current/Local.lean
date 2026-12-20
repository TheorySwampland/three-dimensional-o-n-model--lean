module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Box
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Embed

/-! A factorial observable on fixed lattice arrows lives on a fixed window
of spin coordinates even though the encompassing volume is changing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace XY

open scoped ComplexConjugate

namespace Current

variable {B : Type} [Fintype B] {Λ S : Finset Site} {β : ℝ}

abbrev LatticeArrow := Arrow LatticeBond
abbrev Counts := LatticeArrow → ℕ

def sites (j : B ↪ LatticeArrow) : Finset Site :=
  Finset.univ.image (fun i => (j i).1.1) ∪ Finset.univ.image (fun i => target (j i).1)

theorem source_mem (j : B ↪ LatticeArrow) (i : B) : (j i).1.1 ∈ sites j :=
  Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))

theorem target_mem (j : B ↪ LatticeArrow) (i : B) : target (j i).1 ∈ sites j :=
  Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))

def liftArrow (j : B ↪ LatticeArrow) (h : sites j ⊆ Λ) : B ↪ Arrow ↥(incidentBonds Λ) where
  toFun i := (⟨(j i).1,mem_incident.mpr (.inl (h (source_mem j i)))⟩,(j i).2)
  inj' := by
    intro i k he
    apply j.injective
    exact congrArg (fun a : Arrow ↥(incidentBonds Λ) => (a.1.val,a.2)) he

def word (j : B ↪ LatticeArrow) (k : B → ℕ) : Charge ↥(sites j) :=
  monomial (direction (bondCharge (sites j)) ∘ liftArrow j (Finset.Subset.refl (sites j))) k

theorem inside_apply (Λ : Finset Site) {x : Site} (hx : x ∈ Λ) (y : ↥Λ → Circle) :
    inside Λ x y = y ⟨x,hx⟩ := by
  rw [inside,dite_eq_left hx]
  rfl

theorem bondCharge_apply (e : ↥(incidentBonds Λ)) (hx : e.val.1 ∈ Λ)
    (hy : target e.val ∈ Λ) (y : ↥Λ → Circle) :
    bondCharge Λ e y = y ⟨e.val.1,hx⟩ / y ⟨target e.val,hy⟩ := by
  change inside Λ e.val.1 y / inside Λ (target e.val) y = _
  rw [inside_apply Λ hx,inside_apply Λ hy]

theorem word_extend (j : B ↪ LatticeArrow) (h : sites j ⊆ Λ) (k : B → ℕ) :
    extendCharge h (word j k) = monomial (direction (bondCharge Λ) ∘ liftArrow j h) k := by
  apply DFunLike.ext
  intro y
  let z := fun i : ↥(sites j) => y ⟨i.val,h i.property⟩
  change word j k z = _
  rw [word,monomial_apply,monomial_apply]
  apply Finset.prod_congr rfl
  intro i _
  let e := liftArrow j (Finset.Subset.refl (sites j)) i
  let f := liftArrow j h i
  have he : bondCharge (sites j) e.1 z = bondCharge Λ f.1 y := by
    rw [bondCharge_apply e.1 (source_mem j i) (target_mem j i),
      bondCharge_apply f.1 (h (source_mem j i)) (h (target_mem j i))]
    rfl
  have hd : direction (bondCharge (sites j)) e z = direction (bondCharge Λ) f y := by
    have hi : e.2 = f.2 := rfl
    rw [direction,direction,hi]
    split
    · exact he
    · exact congrArg Inv.inv he
  exact congrArg (· ^ k i) hd

theorem rate_lift (j : B ↪ LatticeArrow) (h : sites j ⊆ Λ) (c : Colour) (β : ℝ) :
    rate (interaction c β Λ) ∘ liftArrow j h = fun _ => β/2 := by
  funext i
  exact congrArg (· / 2) (interaction_eq c β (liftArrow j h i).1 (h (source_mem j i))
    (h (target_mem j i)))

def extendCounts (Λ : Finset Site) (m : Multiplicity Λ) (a : LatticeArrow) : ℕ :=
  if h : a.1 ∈ incidentBonds Λ then m (⟨a.1,h⟩,a.2) else 0

theorem extendCounts_restrict (j : B ↪ LatticeArrow) (h : sites j ⊆ Λ) (m : Multiplicity Λ) :
    extendCounts Λ m ∘ j = m ∘ liftArrow j h := by
  funext i
  have hi : (j i).1 ∈ incidentBonds Λ := mem_incident.mpr (.inl (h (source_mem j i)))
  simp only [Function.comp_apply,extendCounts,dite_eq_left hi]
  rfl

def volume (c : Colour) (hβ : 0 ≤ β) (Λ : Finset Site) : ProbabilityMeasure Counts :=
  (boxLaw c hβ Λ).map (extendCounts Λ)

def sample (j : B ↪ LatticeArrow) (m : Counts) : B → ℕ := m ∘ j

omit [Fintype B] in
theorem measurable_sample (j : B ↪ LatticeArrow) : Measurable (sample j) :=
  Measurable.of_eval fun i => measurable_pi_apply (j i)

theorem measurable_falling (j : B ↪ LatticeArrow) (k : B → ℕ) :
    Measurable fun m => falling (sample j m) k :=
  (measurable_of_countable (fun n => falling n k)).comp (measurable_sample j)

theorem volume_falling (c : Colour) (hβ : 0 ≤ β) (j : B ↪ LatticeArrow)
    (h : sites j ⊆ Λ) (k : B → ℕ) :
    Integrable (fun m => falling (sample j m) k) (volume c hβ Λ).toMeasure ∧
      (∫ m, falling (sample j m) k ∂(volume c hβ Λ).toMeasure) =
        ratePower (fun _ => β/2) k * (moment (spinLaw c β Λ) (word j k)).re := by
  have he := law_falling_restrict (bondCharge Λ) (interaction_nonneg c hβ Λ) (liftArrow j h) k
  rw [rate_lift] at he
  have hf := measurable_falling j k
  have hm := measurable_of_countable (extendCounts Λ)
  rw [volume,ProbabilityMeasure.toMeasure_map,integrable_map_measure hf.aestronglyMeasurable
    hm.aemeasurable,integral_map hm.aemeasurable hf.aestronglyMeasurable,spinLaw_moment c β h,
    word_extend]
  have hr (m) : sample j (extendCounts Λ m) = m ∘ liftArrow j h := extendCounts_restrict j h m
  simp only [Function.comp_def,hr]
  exact he


theorem tendsto_falling (c : Colour) (hβ : 0 ≤ β) (j : B ↪ LatticeArrow) (k : B → ℕ)
    {ι : Type*} {l : Filter ι} {Ω : ι → Finset Site}
    (hΩ : ∀ S : Finset Site, ∀ᶠ i in l, S ⊆ Ω i) :
    Tendsto (fun i => ∫ m, falling (sample j m) k ∂(volume c hβ (Ω i)).toMeasure) l
      (𝓝 (ratePower (fun _ => β/2) k * (moment (spinState c β) (word j k)).re)) := by
  have hs := ((continuous_moment_re (word j k)).tendsto _).comp (tendsto_spinLaw c hβ hΩ)
  exact (hs.const_mul _).congr' ((hΩ (sites j)).mono fun _ hi =>
    (volume_falling c hβ j hi k).2.symm)

end Current

end XY

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
