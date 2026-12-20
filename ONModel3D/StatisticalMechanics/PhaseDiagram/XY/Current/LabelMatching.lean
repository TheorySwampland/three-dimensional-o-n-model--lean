module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.LabelSwitch
import Mathlib.Data.Fintype.Perm

/-! An undirected pairing of the labelled half-edges at one site. For a
given orientation, the compatible pairings correspond bijectively to maps
matching incoming half-edges to outgoing ones. Their uniform mass only
depends on the degree, also at an empty site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label

open MeasureTheory
open scoped ENNReal

/-- A pairing stores its partner map without recording any orientations. -/
abbrev Pairing (H : Type) :=
  {p : H → H // (∀ j, p (p j) = j) ∧ ∀ j, p j ≠ j}

variable {H : Type} {a : H → Bool}

def pairingPerm (p : Pairing H) : Equiv.Perm H :=
  Function.Involutive.toPerm p.val p.property.1

abbrev Incoming (a : H → Bool) := {j // a j = true}

abbrev Outgoing (a : H → Bool) := {j // a j = false}

abbrev Compatible (a : H → Bool) (p : Pairing H) : Prop :=
  ∀ j, a (p.val j) = !(a j)

abbrev Matching (a : H → Bool) := {p : Pairing H // Compatible a p}

def partners (p : Matching a) : Incoming a ≃ Outgoing a where
  toFun j := ⟨p.val.val j.val,(p.property j.val).trans (congrArg Bool.not j.property)⟩
  invFun j := ⟨p.val.val j.val,(p.property j.val).trans (congrArg Bool.not j.property)⟩
  left_inv j := Subtype.ext (p.val.property.1 j.val)
  right_inv j := Subtype.ext (p.val.property.1 j.val)

def partner (e : Incoming a ≃ Outgoing a) (j : H) : H :=
  if h : a j = true then (e ⟨j,h⟩).val else (e.symm ⟨j,Bool.eq_false_iff.mpr h⟩).val

theorem partner_in (e : Incoming a ≃ Outgoing a) (j : Incoming a) :
    partner e j.val = (e j).val := by
  rw [partner,dite_eq_left j.property]

theorem partner_out (e : Incoming a ≃ Outgoing a) (j : Outgoing a) :
    partner e j.val = (e.symm j).val := by
  rw [partner,dite_eq_right (Bool.eq_false_iff.mp j.property)]

theorem partner_involutive (e : Incoming a ≃ Outgoing a) : Function.Involutive (partner e) := by
  intro j
  cases h : a j with
  | true => rw [partner_in e ⟨j,h⟩,partner_out,Equiv.symm_apply_apply]
  | false => rw [partner_out e ⟨j,h⟩,partner_in,Equiv.apply_symm_apply]

theorem partner_opposite (e : Incoming a ≃ Outgoing a) (j : H) :
    a (partner e j) = !(a j) := by
  cases h : a j with
  | true =>
    rw [partner_in e ⟨j,h⟩]
    exact (e ⟨j,h⟩).property
  | false =>
    rw [partner_out e ⟨j,h⟩]
    exact (e.symm ⟨j,h⟩).property

def forgetOrientation (e : Incoming a ≃ Outgoing a) : Matching a := by
  refine ⟨⟨partner e,partner_involutive e,?_⟩,partner_opposite e⟩
  intro j h
  have hj := partner_opposite e j
  rw [h] at hj
  cases ha : a j <;> simp [ha] at hj

def matchingEquiv (a : H → Bool) : Matching a ≃ (Incoming a ≃ Outgoing a) where
  toFun := partners
  invFun := forgetOrientation
  left_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    funext j
    cases h : a j with
    | true => exact partner_in (partners p) ⟨j,h⟩
    | false => exact partner_out (partners p) ⟨j,h⟩
  right_inv e := by
    apply Equiv.ext
    intro j
    exact Subtype.ext (partner_in e j)

theorem compatible_flip {p : Pairing H} (h : Compatible a p) (s : H → Bool)
    (hs : ∀ j, s (p.val j) = s j) :
    Compatible (fun j => if s j then !(a j) else a j) p := by
  intro j
  change (if s (p.val j) then !(a (p.val j)) else a (p.val j)) =
    !(if s j then !(a j) else a j)
  rw [hs j,h j]
  cases s j <;> rfl

variable [Fintype H]

abbrev Balanced (a : H → Bool) : Prop :=
  Fintype.card (Incoming a) = Fintype.card (Outgoing a)

theorem card_in_out (a : H → Bool) :
    Fintype.card (Incoming a) + Fintype.card (Outgoing a) = Fintype.card H := by
  have h := Fintype.card_congr (Equiv.sigmaFiberEquiv a)
  rw [Fintype.card_sigma,Fintype.sum_bool] at h
  exact h

theorem sum_sign_eq_card (a : H → Bool) :
    ∑ j, sign (a j) = (Fintype.card (Incoming a) : ℤ) - Fintype.card (Outgoing a) := by
  calc
    _ = ∑ p : Σ b, {j // a j = b}, sign (a p.2.val) :=
      ((Equiv.sigmaFiberEquiv a).sum_comp (fun j => sign (a j))).symm
    _ = ∑ b : Bool, ∑ _ : {j // a j = b}, sign b := by
      rw [Fintype.sum_sigma]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun j _ => congrArg sign j.property
    _ = _ := by
      rw [Fintype.sum_bool]
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,sign_true,sign_false,
        mul_one,mul_neg,sub_eq_add_neg,Incoming,Outgoing]

theorem balanced_iff_sum_zero (a : H → Bool) : Balanced a ↔ ∑ j, sign (a j) = 0 := by
  rw [sum_sign_eq_card,sub_eq_zero,Nat.cast_inj]

theorem balanced_of_compatible {p : Pairing H} (hp : Compatible a p) : Balanced a :=
  Fintype.card_congr (partners ⟨p,hp⟩)

theorem card_incoming (ha : Balanced a) : Fintype.card (Incoming a) = Fintype.card H / 2 := by
  have h := card_in_out a
  unfold Balanced at ha
  omega

variable [DecidableEq H]

theorem card_matching (ha : Balanced a) :
    Fintype.card (Matching a) = (Fintype.card H / 2).factorial := by
  rw [Fintype.card_congr (matchingEquiv a),Fintype.card_equiv (Fintype.equivOfCardEq ha),
    card_incoming ha]

variable [MeasurableSpace H]

/-- Draw a matching and retain its undirected partner map. -/
def matchingLaw (ha : Balanced a) : ProbabilityMeasure (Pairing H) := by
  letI : Nonempty (Matching a) :=
    Fintype.card_pos_iff.mp ((card_matching ha).symm ▸ Nat.factorial_pos _)
  let μ : ProbabilityMeasure (Matching a) := ⟨ProbabilityTheory.uniformOn Set.univ,inferInstance⟩
  exact μ.map Subtype.val

variable [MeasurableSingletonClass H]

theorem matchingLaw_singleton (ha : Balanced a) (p : Pairing H) :
    (matchingLaw ha).toMeasure {p} =
      if Compatible a p then ((Fintype.card H / 2).factorial : ℝ≥0∞)⁻¹ else 0 := by
  change (ProbabilityTheory.uniformOn (Set.univ : Set (Matching a))).map Subtype.val {p} = _
  rw [Measure.map_apply measurable_subtypeVal (measurableSet_singleton p),
    ProbabilityTheory.uniformOn_univ,card_matching ha]
  split
  · rename_i hp
    have he : (Subtype.val : Matching a → Pairing H) ⁻¹' {p} = {⟨p,hp⟩} := by
      ext q
      change q.val = (⟨p,hp⟩ : Matching a).val ↔ q = ⟨p,hp⟩
      exact Subtype.val_injective.eq_iff
    rw [he,Measure.count_singleton,one_div]
  · rename_i hp
    have he : (Subtype.val : Matching a → Pairing H) ⁻¹' {p} = ∅ := by
      apply Set.preimage_singleton_eq_empty.mpr
      rintro ⟨q,rfl⟩
      exact hp q.property
    rw [he,measure_empty,ENNReal.zero_div]

theorem matchingLaw_mass (ha : Balanced a) {p : Pairing H} (hp : Compatible a p) :
    (matchingLaw ha).toMeasure.real {p} = ((Fintype.card H / 2).factorial : ℝ)⁻¹ := by
  rw [measureReal_def,matchingLaw_singleton,ite_eq_left hp,ENNReal.toReal_inv,ENNReal.toReal_natCast]

theorem matchingLaw_mass_eq {b : H → Bool} (ha : Balanced a) (hb : Balanced b) {p : Pairing H}
    (hp : Compatible a p) (hq : Compatible b p) :
    (matchingLaw ha).toMeasure.real {p} = (matchingLaw hb).toMeasure.real {p} := by
  rw [matchingLaw_mass ha hp,matchingLaw_mass hb hq]

theorem matchingLaw_ae (ha : Balanced a) : ∀ᵐ p ∂(matchingLaw ha).toMeasure, Compatible a p := by
  change ∀ᵐ p ∂(ProbabilityTheory.uniformOn (Set.univ : Set (Matching a))).map Subtype.val,
    Compatible a p
  rw [ae_map_iff measurable_subtypeVal.aemeasurable MeasurableSet.of_discrete]
  exact Filter.Eventually.of_forall fun p => p.property

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label
end
