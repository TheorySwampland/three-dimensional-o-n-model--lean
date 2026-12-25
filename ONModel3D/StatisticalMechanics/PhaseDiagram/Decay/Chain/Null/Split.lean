module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Null.Reflect

/-! A window is a sum of its parts and of its sites, so a mean which is small for all words of
parts is small for the word itself, items 3 and 4 of the survey. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open MeasureTheory
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open scoped ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {R : ℕ}
  {κ L C η : ℝ} {V W : List Atom} {d d' : Atom} {F : SpinConfiguration N → ℂ}

theorem Spread.perm (h : Spread κ L C R V) (hp : V.Perm W) : Spread κ L C R W := by
  refine ⟨fun a ha => h.bounded a (hp.mem_iff.mpr ha),(hp.pairwise_iff ?_).mp h.apart⟩
  exact fun {a b} hab x hx y hy => dist_comm y x ▸ hab y hy x hx

/-- The first label may be replaced by a part of it. -/
theorem Spread.part (h : Spread κ L C R (d :: W)) (hw : d'.weight ≤ d.weight)
    (hs : d'.region ⊆ d.region) : Spread κ L C R (d' :: W) := by
  obtain ⟨h1,h2⟩ := List.pairwise_cons.mp h.apart
  refine ⟨fun a ha => ?_,List.pairwise_cons.mpr ⟨fun a ha x hx => h1 a ha x (hs hx),h2⟩⟩
  rcases List.mem_cons.mp ha with rfl | ha
  · obtain ⟨h3,h4⟩ := h.bounded d List.mem_cons_self
    exact ⟨hw.trans h3,fun x hx => h4 x (hs hx)⟩
  · exact h.bounded a (List.mem_cons_of_mem _ ha)

theorem Spread.tail (h : Spread κ L C R (d :: W)) : Spread κ L C R W :=
  ⟨fun a ha => h.bounded a (List.mem_cons_of_mem _ ha),(List.pairwise_cons.mp h.apart).2⟩

theorem Spread.left (h : Spread κ L C R (V ++ W)) : Spread κ L C R V :=
  ⟨fun a ha => h.bounded a (List.mem_append_left _ ha),(List.pairwise_append.mp h.apart).1⟩

theorem Spread.right (h : Spread κ L C R (V ++ W)) : Spread κ L C R W :=
  ⟨fun a ha => h.bounded a (List.mem_append_right _ ha),(List.pairwise_append.mp h.apart).2.1⟩

theorem signed_add (s : Bool) (z w : ℂ) : signed s (z + w) = signed s z + signed s w := by
  cases s <;> simp [signed]

theorem wave_add (s : Bool) (v w : Site →₀ ℝ) (σ : SpinConfiguration N) :
    (Atom.wave s (v + w)).value i j ν R σ =
      (Atom.wave s v).value i j ν R σ + (Atom.wave s w).value i j ν R σ := by
  simp only [Atom.value]
  rw [Finsupp.sum_add_index' (by simp) (by intros; push_cast; ring),signed_add,add_div]

theorem filter_region (s : Bool) (p : Site → Prop) [DecidablePred p] (w : Site →₀ ℝ) {x : Site}
    (hx : x ∈ (Atom.wave s (w.filter p)).region) : x ∈ (Atom.wave s w).region ∧ p x := by
  simpa [Atom.region,Finsupp.support_filter] using hx

theorem filter_weight (s : Bool) (p : Site → Prop) [DecidablePred p] (w : Site →₀ ℝ) :
    (Atom.wave s (w.filter p)).weight ≤ (Atom.wave s w).weight := by
  simp only [Atom.weight,Finsupp.sum]
  rw [Finsupp.support_filter]
  refine (Finset.sum_congr rfl fun x hx => ?_).trans_le (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset p _) fun x _ _ => abs_nonneg (w x))
  rw [Finsupp.filter_apply_pos _ _ (Finset.mem_filter.mp hx).2]

/-- The mean of a word times an observable. -/
def against (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ)
    (F : SpinConfiguration N → ℂ) (W : List Atom) : ℝ :=
  (∫ σ, F σ * value i j ν R W σ ∂ν.toMeasure).re

theorem against_perm (hp : V.Perm W) : against i j ν R F V = against i j ν R F W := by
  have h (σ : SpinConfiguration N) : value i j ν R V σ = value i j ν R W σ :=
    (hp.map _).prod_eq
  simp only [against,h]

theorem against_integrable (hF : Continuous F) (W : List Atom) :
    Integrable (fun σ => F σ * value i j ν R W σ) ν.toMeasure :=
  (hF.mul (continuous_value i j ν R W)).integrable_of_hasCompactSupport (.of_compactSpace _)

theorem against_add (hF : Continuous F) (s : Bool) (v w : Site →₀ ℝ) (W : List Atom) :
    against i j ν R F (.wave s (v + w) :: W) =
      against i j ν R F (.wave s v :: W) + against i j ν R F (.wave s w :: W) := by
  have h (σ : SpinConfiguration N) : F σ * value i j ν R (.wave s (v + w) :: W) σ =
      F σ * value i j ν R (.wave s v :: W) σ + F σ * value i j ν R (.wave s w :: W) σ := by
    simp only [value,List.map_cons,List.prod_cons,wave_add]
    ring
  simp only [against,h]
  rw [integral_add (against_integrable hF _) (against_integrable hF _),Complex.add_re]

/-- Every label meets the condition `p` or its negation. -/
def Pure (p : Site → Prop) (d : Atom) : Prop := (∀ x ∈ d.region, p x) ∨ ∀ x ∈ d.region, ¬ p x

/-- Each window is split into two parts by a condition on the sites. -/
theorem split_bound (hF : Continuous F) (p : Site → Prop) (n : ℕ) (hη : 0 ≤ η)
    (h : ∀ V : List Atom, V.length ≤ n → Spread κ L C R V → (∀ d ∈ V, Pure p d) →
      (∀ d ∈ V, ∃ d' ∈ W, d.region ⊆ d'.region) → |against i j ν R F V| ≤ η)
    (hn : W.length ≤ n) (hS : Spread κ L C R W) :
    |against i j ν R F W| ≤ 2 ^ W.length * η := by
  classical
  suffices h1 : ∀ U V : List Atom, (∀ d ∈ U, d ∈ W) → V.length + U.length ≤ n →
      Spread κ L C R (V ++ U) → (∀ d ∈ V, Pure p d) →
      (∀ d ∈ V, ∃ d' ∈ W, d.region ⊆ d'.region) →
        |against i j ν R F (V ++ U)| ≤ 2 ^ U.length * η by
    simpa using h1 W [] (fun _ h => h) (by simpa using hn) (by simpa using hS) (by simp) (by simp)
  intro U
  induction U with
  | nil =>
    intro V _ h2 h3 h4 h5
    simp only [List.append_nil] at h3 ⊢
    simpa using h V (by simpa using h2) h3 h4 h5
  | cons d U ih =>
    intro V hU h2 h3 h4 h5
    have hp (d' : Atom) : (V ++ d' :: U).Perm (d' :: (V ++ U)) := List.perm_middle
    have h6 (d' : Atom) (hw : d'.weight ≤ d.weight) (hs : d'.region ⊆ d.region)
        (hd : Pure p d') : |against i j ν R F (d' :: (V ++ U))| ≤ 2 ^ U.length * η := by
      refine ih (d' :: V) (fun e he => hU e (List.mem_cons_of_mem _ he)) ?_ ?_ ?_ ?_
      · simp only [List.length_cons] at h2 ⊢
        omega
      · exact (h3.perm (hp d)).part hw hs
      · exact fun e he => (List.mem_cons.mp he).elim (fun h => h ▸ hd) (h4 e)
      · exact fun e he => (List.mem_cons.mp he).elim
          (fun h => ⟨d,hU d List.mem_cons_self,h ▸ hs⟩) (h5 e)
    rw [against_perm (hp d),List.length_cons,pow_succ]
    have h7 : 0 ≤ 2 ^ U.length * η := by positivity
    cases d with
    | pole s x =>
      refine (h6 (.pole s x) le_rfl subset_rfl ?_).trans (by linarith)
      by_cases hx : p x
      · exact .inl fun y hy => Finset.mem_singleton.mp hy ▸ hx
      · exact .inr fun y hy => Finset.mem_singleton.mp hy ▸ hx
    | wave s w =>
      rw [← Finsupp.filter_add_filter_not w p,against_add hF]
      refine (abs_add_le _ _).trans ?_
      have h8 := h6 (.wave s (w.filter p)) (filter_weight s p w)
        (fun x hx => (filter_region s p w hx).1) (.inl fun x hx => (filter_region s p w hx).2)
      have h9 := h6 (.wave s (w.filter fun x => ¬ p x)) (filter_weight s _ w)
        (fun x hx => (filter_region s _ w hx).1) (.inr fun x hx => (filter_region s _ w hx).2)
      linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
