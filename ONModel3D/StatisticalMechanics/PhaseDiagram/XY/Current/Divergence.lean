module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Local
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.MeasureTheory.Group.Arithmetic

/-! The exponent at an interior site is the number of departures minus
the number of arrivals. Crossing bonds contribute only at their interior
endpoint. Thus a character sector enforces a pointwise integer constraint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open MeasureTheory

namespace XY
namespace Current

variable {Λ : Finset Site} {β : ℝ}

/-- Signed multiplicity in the positive coordinate direction. -/
def net (m : Counts) (e : LatticeBond) : ℤ := (m (e,true) : ℤ) - m (e,false)

/-- Net outflow, including all six bonds incident to the site. -/
def divergence (m : Counts) (x : Site) : ℤ :=
  ∑ i : Fin 3, (net m (x,i) - net m (x - Pi.single i 1,i))

theorem measurable_net (e : LatticeBond) : Measurable fun m => net m e := by
  have h (a : LatticeArrow) : Measurable fun m : Counts => (m a : ℤ) :=
    (measurable_of_countable (fun n : ℕ => (n : ℤ))).comp (measurable_pi_apply a)
  exact (h (e,true)).sub (h (e,false))

theorem measurable_divergence (x : Site) : Measurable fun m => divergence m x :=
  Finset.measurable_fun_sum _ fun i _ =>
    (measurable_net (x,i)).sub (measurable_net (x - Pi.single i 1,i))

theorem divergence_eq_of_agree (x : Site) {m n : Counts}
    (h : ∀ a : LatticeArrow, a.1 ∈ incidentBonds {x} → m a = n a) :
    divergence m x = divergence n x := by
  have he (e : LatticeBond) (he : e ∈ incidentBonds {x}) : net m e = net n e := by
    rw [net,net,h (e,true) he,h (e,false) he]
  apply Finset.sum_congr rfl
  intro i _
  rw [he (x,i) (mem_incident.mpr (.inl (Finset.mem_singleton_self _))),
    he (x - Pi.single i 1,i) (mem_incident.mpr (.inr (by simp [target])))]

private theorem prod_zpow_sum {I : Type} (s : Finset I) (w : I → ℤ) (z : Circle) :
    ∏ i ∈ s, z ^ w i = z ^ ∑ i ∈ s, w i := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty,Finset.sum_empty,zpow_zero]
  | @insert i s hi ih => rw [Finset.prod_insert hi,Finset.sum_insert hi,ih,zpow_add]

private theorem inside_other (x : ↥Λ) (z : Circle) {y : Site} (hy : y ≠ x.val) :
    inside Λ y (Pi.mulSingle x z) = 1 := by
  unfold inside
  split
  · rename_i h
    change (Pi.mulSingle x z : ↥Λ → Circle) ⟨y,h⟩ = 1
    exact Pi.mulSingle_eq_of_ne (M := fun _ : ↥Λ => Circle)
      (show (⟨y,h⟩ : ↥Λ) ≠ x from fun he => hy (congrArg Subtype.val he)) z
  · rfl

private theorem prod_endpoint (x : ↥Λ) (z : Circle) (w : LatticeBond → ℤ)
    (endpoint : LatticeBond → Site) (a : Fin 3 → Site)
    (ha : ∀ e, endpoint e = x.val ↔ e.1 = a e.2)
    (hi : ∀ i, (a i,i) ∈ incidentBonds Λ) :
    ∏ e ∈ incidentBonds Λ, inside Λ (endpoint e) (Pi.mulSingle x z) ^ w e =
      z ^ ∑ i, w (a i,i) := by
  let j : Fin 3 ↪ LatticeBond := ⟨fun i => (a i,i),fun _ _ he => congrArg Prod.snd he⟩
  have hs : Finset.univ.map j ⊆ incidentBonds Λ := by
    intro e he
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp he
    exact hi i
  have hu (e : LatticeBond) (_ : e ∈ incidentBonds Λ) (hne : e ∉ Finset.univ.map j) :
      inside Λ (endpoint e) (Pi.mulSingle x z) ^ w e = 1 := by
    have h : endpoint e ≠ x.val := by
      intro he
      apply hne
      exact Finset.mem_map.mpr ⟨e.2,Finset.mem_univ _,Prod.ext ((ha e).mp he).symm rfl⟩
    rw [inside_other x z h,one_zpow]
  rw [← Finset.prod_subset hs hu,Finset.prod_map,← prod_zpow_sum]
  apply Finset.prod_congr rfl
  intro i _
  rw [(ha (j i)).mpr rfl,inside_apply Λ x.property,Pi.mulSingle_eq_same]
  rfl

theorem monomial_bond_apply (m : Multiplicity Λ) (y : ↥Λ → Circle) :
    monomial (direction (bondCharge Λ)) m y =
      ∏ e ∈ incidentBonds Λ,
        (inside Λ e.1 y / inside Λ (target e) y) ^ net (extendCounts Λ m) e := by
  rw [monomial_apply,Fintype.prod_prod_type,← Finset.prod_coe_sort (incidentBonds Λ)]
  apply Finset.prod_congr rfl
  intro e _
  have hnet : net (extendCounts Λ m) e.val = (m (e,true) : ℤ) - m (e,false) := by
    simp only [net,extendCounts,dite_eq_left e.property]
  rw [Fintype.prod_bool,hnet,zpow_natCast_sub_natCast]
  change bondCharge Λ e y ^ m (e,true) * (bondCharge Λ e y)⁻¹ ^ m (e,false) =
    bondCharge Λ e y ^ m (e,true) / bondCharge Λ e y ^ m (e,false)
  rw [inv_pow,div_eq_mul_inv]

theorem monomial_mulSingle (m : Multiplicity Λ) (x : ↥Λ) (z : Circle) :
    monomial (direction (bondCharge Λ)) m (Pi.mulSingle x z) =
      z ^ divergence (extendCounts Λ m) x.val := by
  have hs := prod_endpoint x z (net (extendCounts Λ m)) Prod.fst (fun _ => x.val)
    (fun _ => Iff.rfl) (fun _ => mem_incident.mpr (.inl x.property))
  have ht := prod_endpoint x z (net (extendCounts Λ m)) target
    (fun i => x.val - Pi.single i 1) (fun _ => eq_sub_iff_add_eq.symm)
    (fun _ => mem_incident.mpr (.inr (by simp [target])))
  rw [monomial_bond_apply]
  simp only [div_zpow,Finset.prod_div_distrib,hs,ht,divergence,Finset.sum_sub_distrib,zpow_sub]
  rw [div_eq_mul_inv]

section IntegerCharge

variable {I : Type} [Fintype I]

/-- Fourier insertion with integer exponents at the sites of a finite set. -/
def integerCharge (q : I → ℤ) : Charge I := ∏ i, evaluation i ^ q i

theorem integerCharge_apply (q : I → ℤ) (y : I → Circle) :
    integerCharge q y = ∏ i, y i ^ q i := by
  change evalHom y (∏ i, evaluation i ^ q i) = _
  rw [map_prod]
  simp only [map_zpow]
  rfl

variable [DecidableEq I]

theorem integerCharge_mulSingle (q : I → ℤ) (i : I) (z : Circle) :
    integerCharge q (Pi.mulSingle i z) = z ^ q i := by
  rw [integerCharge_apply,Finset.prod_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [Pi.mulSingle_eq_same]
  · intro j _ h
    rw [Pi.mulSingle_eq_of_ne h,one_zpow]

private theorem charge_eq_one_iff (p : Charge I) (q : I → ℤ)
    (h : ∀ i z, p (Pi.mulSingle i z) = z ^ q i) :
    p = 1 ↔ ∀ i, q i = 0 := by
  constructor
  · intro hp i
    by_contra hq
    have hn : (q i : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hq
    have he := h i (Circle.exp (Real.pi / (q i : ℝ)))
    rw [hp,← Circle.exp_intCast_mul,mul_div_cancel₀ _ hn] at he
    exact Circle.exp_pi_ne_one he.symm
  · intro hq
    apply DFunLike.ext
    intro y
    change p y = 1
    rw [← Finset.univ_prod_mulSingle y,map_prod]
    exact Finset.prod_eq_one fun i _ => by rw [h,hq,zpow_zero]

end IntegerCharge

theorem monomial_eq_one_iff_divergence (m : Multiplicity Λ) :
    monomial (direction (bondCharge Λ)) m = 1 ↔
      ∀ x ∈ Λ, divergence (extendCounts Λ m) x = 0 := by
  rw [charge_eq_one_iff _ (fun x : ↥Λ => divergence (extendCounts Λ m) x.val)
    (monomial_mulSingle m)]
  exact ⟨fun h x hx => h ⟨x,hx⟩,fun h x => h x.val x.property⟩

theorem insertion_iff_divergence (m : Multiplicity Λ) (q : ↥Λ → ℤ) :
    integerCharge q * monomial (direction (bondCharge Λ)) m = 1 ↔
      ∀ x : ↥Λ, q x + divergence (extendCounts Λ m) x.val = 0 := by
  apply charge_eq_one_iff
  intro x z
  change integerCharge q (Pi.mulSingle x z) *
    monomial (direction (bondCharge Λ)) m (Pi.mulSingle x z) = _
  rw [integerCharge_mulSingle,monomial_mulSingle,zpow_add]

theorem box_divergence (c : Colour) (hβ : 0 ≤ β) (Λ : Finset Site) :
    ∀ᵐ m ∂(boxLaw c hβ Λ).toMeasure, ∀ x ∈ Λ, divergence (extendCounts Λ m) x = 0 := by
  refine ae_iff_of_countable.mpr fun m hm => (monomial_eq_one_iff_divergence m).mp ?_
  by_contra he
  apply hm
  rw [boxLaw,law_singleton]
  simp [mass,sector,he]

theorem volume_divergence (c : Colour) (hβ : 0 ≤ β) {x : Site} (hx : x ∈ Λ) :
    ∀ᵐ m ∂(volume c hβ Λ).toMeasure, divergence m x = 0 := by
  rw [volume,ProbabilityMeasure.toMeasure_map,
    ae_map_iff (measurable_of_countable (extendCounts Λ)).aemeasurable
      (measurableSet_eq_fun (measurable_divergence x) measurable_const)]
  exact (box_divergence c hβ Λ).mono fun _ hm => hm x hx

end Current
end XY

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
