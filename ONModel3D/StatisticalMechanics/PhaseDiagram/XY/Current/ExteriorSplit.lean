module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Exterior

/-! The exterior and the interior of a finite region determine the network
exactly. No copy numbers on crossing bonds are discarded or reassigned. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label

open Filter MeasureTheory ProbabilityTheory

variable {S : Finset Site} {ω η : Network}

def splitNetwork (S : Finset Site) (ω : Network) : Exterior S × Region S S :=
  (readExterior S ω,readRegion S S ω)

def exteriorBond (u : Exterior S) (e : {e // e ∉ internalBonds S}) : BondTape :=
  u (.inl e)

def exteriorPair (u : Exterior S) (x : {x // x ∉ S}) : SitePair :=
  u (.inr x)

def joinNetwork (S : Finset Site) (z : Exterior S × Region S S) : Network :=
  (fun e => if h : e ∈ internalBonds S then z.2.1 ⟨e,h⟩ else exteriorBond z.1 ⟨e,h⟩,
   fun x => if h : x ∈ S then z.2.2 ⟨x,h⟩ else exteriorPair z.1 ⟨x,h⟩)

theorem measurable_splitNetwork (S : Finset Site) : Measurable (splitNetwork S) :=
  (measurable_readExterior S).prodMk (measurable_readRegion S S)

theorem measurable_joinNetwork (S : Finset Site) : Measurable (joinNetwork S) := by
  refine Measurable.prodMk (Measurable.of_eval fun e => ?_) (Measurable.of_eval fun x => ?_)
  · by_cases h : e ∈ internalBonds S
    · simp only [dite_eq_left h]
      exact (measurable_pi_apply (⟨e,h⟩ : ↥(internalBonds S))).comp measurable_snd.fst
    · simp only [dite_eq_right h]
      exact (measurable_pi_apply (X := ExteriorValue S) (.inl ⟨e,h⟩)).comp measurable_fst
  · by_cases h : x ∈ S
    · simp only [dite_eq_left h]
      exact (measurable_pi_apply (⟨x,h⟩ : ↥S)).comp measurable_snd.snd
    · simp only [dite_eq_right h]
      exact (measurable_pi_apply (X := ExteriorValue S) (.inr ⟨x,h⟩)).comp measurable_fst

theorem joinNetwork_split (S : Finset Site) (ω : Network) :
    joinNetwork S (splitNetwork S ω) = ω := by
  apply Prod.ext
  · funext e
    unfold joinNetwork
    dsimp only
    split <;> rfl
  · funext x
    unfold joinNetwork
    dsimp only
    split <;> rfl

theorem splitNetwork_join (S : Finset Site) (z : Exterior S × Region S S) :
    splitNetwork S (joinNetwork S z) = z := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext i
    cases i with
    | inl e =>
      change (if h : e.val ∈ internalBonds S then z.2.1 ⟨e.val,h⟩
        else exteriorBond z.1 ⟨e.val,h⟩) = exteriorBond z.1 e
      rw [dite_eq_right e.property]
    | inr x =>
      change (if h : x.val ∈ S then z.2.2 ⟨x.val,h⟩
        else exteriorPair z.1 ⟨x.val,h⟩) = exteriorPair z.1 x
      rw [dite_eq_right x.property]
  · funext e
    change (if h : e.val ∈ internalBonds S then z.2.1 ⟨e.val,h⟩
      else exteriorBond z.1 ⟨e.val,h⟩) = z.2.1 e
    rw [dite_eq_left e.property]
  · funext x
    change (if h : x.val ∈ S then z.2.2 ⟨x.val,h⟩
      else exteriorPair z.1 ⟨x.val,h⟩) = z.2.2 x
    rw [dite_eq_left x.property]

def networkEquiv (S : Finset Site) : Network ≃ᵐ Exterior S × Region S S where
  toFun := splitNetwork S
  invFun := joinNetwork S
  left_inv := joinNetwork_split S
  right_inv := splitNetwork_join S
  measurable_toFun := measurable_splitNetwork S
  measurable_invFun := measurable_joinNetwork S

theorem readExterior_congr (he : ∀ e ∉ internalBonds S, η.1 e = ω.1 e)
    (hx : ∀ x ∉ S, η.2 x = ω.2 x) : readExterior S η = readExterior S ω := by
  funext i
  cases i with
  | inl e => exact he e.val e.property
  | inr x => exact hx x.val x.property

theorem joinNetwork_replacement (he : ∀ e ∉ internalBonds S, η.1 e = ω.1 e)
    (hx : ∀ x ∉ S, η.2 x = ω.2 x) :
    joinNetwork S (readExterior S ω,readRegion S S η) = η := by
  rw [← readExterior_congr he hx]
  exact joinNetwork_split S η

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label
end
