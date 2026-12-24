module

public import ONModel3D.StatisticalMechanics.Stiffness.Frozen.Block
public import ONModel3D.StatisticalMechanics.Stiffness.Frozen.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The covariance of two signs in a finite region, for fixed bond strengths
and fields. Boxes with strong interior bonds are opened with a fixed
probability, and the remaining event is paid by the overlap of two copies,
continuity/scalar-variance/projection.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Frozen

open scoped Classical
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open Scalar (cells Separated)

variable {Λ : Finset Site} {J : LatticeBond → ℝ} {g : Site → ℝ} {x y : Site}

/-- The covariance of two signs with positive exterior signs. -/
def covariance (Λ : Finset Site) (J : LatticeBond → ℝ) (g : Site → ℝ) (x y : Site) : ℝ :=
  plus Λ J g (fun ω => sign (ω x) * sign (ω y)) -
    plus Λ J g (fun ω => sign (ω x)) * plus Λ J g fun ω => sign (ω y)

/-- The probability of a nonpositive overlap of two independent copies with
amplitudes `a`. -/
def overlap (Λ : Finset Site) (J : LatticeBond → ℝ) (g : Site → ℝ) (U : Finset Site)
    (a : Site → ℝ) : ℝ :=
  ∑ b : ↥Λ → Bool, ∑ c : ↥Λ → Bool,
    (if (∑ x ∈ U, a x * sign (merge (fun _ => true) b x) *
        (a x * sign (merge (fun _ => true) c x))) ≤ 0 then (1:ℝ) else 0) *
      (chance Λ J g (fun _ => true) b * chance Λ J g (fun _ => true) c)

theorem signAt_place (b : ↥Λ → Bool) (x : Site) :
    signAt b (place Λ x) = sign (merge (fun _ => true) b x) := by
  by_cases hx : x ∈ Λ
  · rw [place_in hx, merge_in _ _ hx]
    rfl
  · rw [place_out hx, merge_out _ _ hx]
    rfl

theorem wiring_energy (Λ : Finset Site) (J : LatticeBond → ℝ) (g : Site → ℝ) (b : ↥Λ → Bool) :
    (∑ e, strength J g e * monomial ((wiring Λ).term e) b) =
      energy Λ J g (merge (fun _ => true) b) := by
  rw [Fintype.sum_sum_type, energy, ← Finset.sum_coe_sort (incidentBonds Λ),
    ← Finset.sum_coe_sort Λ]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun e _ => ?_) (Finset.sum_congr rfl fun x _ => ?_)
  · rw [Wiring.monomial_term]
    change J e.val * (signAt b (place Λ e.val.1) * signAt b (place Λ (target e.val))) = _
    rw [signAt_place, signAt_place]
  · rw [Wiring.monomial_term]
    change g x.val * (signAt b (some x) * signAt b none) = _
    rw [show signAt b none = 1 from rfl, mul_one, merge_in _ _ x.property]
    rfl

theorem wiring_chance (Λ : Finset Site) (J : LatticeBond → ℝ) (g : Site → ℝ) (b : ↥Λ → Bool) :
    (wiring Λ).chance (strength J g) b = chance Λ J g (fun _ => true) b := by
  have h (b : ↥Λ → Bool) : boltzmann Finset.univ (wiring Λ).term (strength J g) b =
      Real.exp (energy Λ J g (merge (fun _ => true) b)) := by
    rw [boltzmann, wiring_energy]
  rw [Wiring.chance, chance, h, partition, numerator]
  simp only [h, monomial_zero, mul_one]

theorem openMass_covariance (hx : x ∈ Λ) (hy : y ∈ Λ) (J : LatticeBond → ℝ) (g : Site → ℝ) :
    (wiring Λ).openMass (strength J g) ⟨x,hx⟩ ⟨y,hy⟩
      {o | some ⟨x,hx⟩ ∉ (wiring Λ).component o} = covariance Λ J g x y := by
  rw [Wiring.openMass_apart]
  simp only [Wiring.mean, wiring_chance, ← place_in hx, ← place_in hy, signAt_place]
  rfl

theorem openMass_overlap (hx : x ∈ Λ) (hy : y ∈ Λ) (hJ : ∀ e, 0 ≤ J e) (hg : ∀ x, 0 ≤ g x)
    {U : Finset Site} (hU : U ⊆ Λ) (a : Site → ℝ) :
    (wiring Λ).openMass (strength J g) ⟨x,hx⟩ ⟨y,hy⟩
      {o | ∀ z ∈ U, place Λ z ∉ (wiring Λ).component o} ≤ 2 * overlap Λ J g U a := by
  have h := Wiring.openMass_avoid (G := wiring Λ) (strength_nonneg hJ hg) ⟨x,hx⟩ ⟨y,hy⟩
    (U.subtype (· ∈ Λ)) fun z => a z.val ^ 2
  have he : {o | ∀ z ∈ U, place Λ z ∉ (wiring Λ).component o} =
      {o | ∀ z ∈ U.subtype (· ∈ Λ), some z ∉ (wiring Λ).component o} := by
    ext o
    constructor
    · intro ho z hz
      rw [← place_in z.property]
      exact ho z.val (Finset.mem_subtype.mp hz)
    · intro ho z hz
      rw [place_in (hU hz)]
      exact ho ⟨z, hU hz⟩ (Finset.mem_subtype.mpr hz)
  rw [he]
  refine h.trans_eq (congrArg (2 * ·) ?_)
  unfold Wiring.mismatch overlap
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  rw [wiring_chance, wiring_chance]
  have hs : (∑ z ∈ U.subtype (· ∈ Λ), a z.val ^ 2 * (signAt b (some z) * signAt c (some z))) =
      ∑ x ∈ U, a x * sign (merge (fun _ => true) b x) *
        (a x * sign (merge (fun _ => true) c x)) := by
    rw [← Finset.sum_subtype_of_mem _ hU]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← place_in z.property, signAt_place, signAt_place]
    ring
  rw [hs]

theorem overlap_nonneg (Λ : Finset Site) (J : LatticeBond → ℝ) (g : Site → ℝ)
    (U : Finset Site) (a : Site → ℝ) : 0 ≤ overlap Λ J g U a :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg (ite_nonneg zero_le_one le_rfl)
      (mul_nonneg (chance_pos _ _ _ _ _).le (chance_pos _ _ _ _ _).le)

/-- The probability that all interior bonds of a box of radius `r` are open. -/
def success (κ : ℝ) (r : ℕ) : ℝ := (Real.tanh κ ^ 2) ^ (3*(2*r+1)^3)

theorem success_pos {κ : ℝ} (hκ : 0 < κ) (r : ℕ) : 0 < success κ r := by
  have : 0 < Real.tanh κ := by
    rw [Real.tanh_eq]
    exact div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith)))
      (add_pos (Real.exp_pos _) (Real.exp_pos _))
  exact pow_pos (pow_pos this 2) _

theorem success_le (κ : ℝ) (r : ℕ) : success κ r ≤ 1 :=
  pow_le_one₀ (sq_nonneg _) (Real.tanh_sq_lt_one κ).le

theorem tanh_mono {s t : ℝ} (h : s ≤ t) : Real.tanh s ≤ Real.tanh t := by
  have hs (s : ℝ) : Real.tanh s = 1 - 2 / (Real.exp (2*s) + 1) := by
    have h1 := Real.exp_pos s
    have h2 : Real.exp (2*s) = Real.exp s * Real.exp s := by rw [← Real.exp_add, two_mul]
    have h3 : 0 < Real.exp s * Real.exp s := mul_pos h1 h1
    rw [Real.tanh_eq, h2, Real.exp_neg]
    field_simp
    ring
  rw [hs, hs]
  refine sub_le_sub_left (div_le_div_of_nonneg_left zero_le_two
    (add_pos (Real.exp_pos _) one_pos) (add_le_add_left (Real.exp_le_exp.mpr ?_) _)) _
  exact mul_le_mul_of_nonneg_left h zero_le_two

theorem success_le_prod {κ : ℝ} (hκ : 0 ≤ κ) {r : ℕ} {c : Site}
    (h : ∀ e : LatticeBond, e.1 ∈ move c (box r) → target e ∈ move c (box r) → κ ≤ J e) :
    success κ r ≤ ∏ e ∈ inner Λ r c, extra (strength J g) e := by
  refine (pow_le_pow_of_le_one (sq_nonneg _) (Real.tanh_sq_lt_one κ).le
    (inner_card Λ r c)).trans ?_
  rw [← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) fun e he => ?_
  obtain ⟨b, rfl, h₁, h₂⟩ := mem_inner.mp he
  exact pow_le_pow_left₀ (tanh_nonneg hκ) (tanh_mono (h b.val h₁ h₂)) 2

/-- The covariance at fixed couplings in a region containing all the boxes. -/
theorem covariance_le {κ : ℝ} (hκ : 0 ≤ κ) {r k L : ℕ} {A : Finset (Finset Site)}
    (hJ : ∀ e, 0 ≤ J e) (hg : ∀ x, 0 ≤ g x) (a : Site → ℝ)
    (hx : x ∈ Λ) (hy : y ∈ Λ) (hl : dist x y = (L:ℝ))
    (hgood : ∀ C ∈ A, C.card = k ∧ Separated r C)
    (hpath : ∀ P : Set Site, x ∈ P →
      (∀ p ∈ P, ∀ a : ℕ, 2*a ≤ L → ∃ q ∈ P, dist p q = (a:ℝ)) →
      ∃ C ∈ A, ∀ c ∈ C, ∃ p ∈ P, p ∈ move c (box r))
    (hinside : ∀ C ∈ A, cells r C ⊆ Λ)
    (hopen : ∀ C ∈ A, ∀ B ⊆ C, k ≤ 2*B.card → ∃ c ∈ B, ∀ e : LatticeBond,
      e.1 ∈ move c (box r) → target e ∈ move c (box r) → κ ≤ J e) :
    covariance Λ J g x y ≤ (1 - success κ r)^(k/4) +
      ∑ C ∈ A, ∑ S ∈ C.powerset.filter (fun S => k ≤ 4*S.card), 2 * overlap Λ J g (cells r S) a := by
  have hs := strength_nonneg (Λ := Λ) hJ hg
  have hq : success κ r ∈ Set.Icc (0:ℝ) 1 :=
    ⟨pow_nonneg (sq_nonneg _) _, success_le κ r⟩
  rw [← openMass_covariance hx hy]
  have hsub : {o | some ⟨x,hx⟩ ∉ (wiring Λ).component o} ⊆
      {o | some ⟨x,hx⟩ ∉ (wiring Λ).component o ∧ o ∉ Avoided Λ r k A} ∪ Avoided Λ r k A := by
    intro o ho
    by_cases h : o ∈ Avoided Λ r k A
    · exact .inr h
    · exact .inl ⟨ho, h⟩
  refine (Wiring.openMass_mono hs _ _ hsub).trans ((Wiring.openMass_union_le hs _ _ _ _).trans
    (add_le_add ?_ ?_))
  · refine Wiring.openMass_le hs _ (pow_nonneg (sub_nonneg.mpr hq.2) _) fun D hD F => ?_
    have h := block_le (extra_mem (strength J g)) hq hx hy hl hgood hpath hinside
      (fun C hC B hB hk => by
        obtain ⟨c, hc, h⟩ := hopen C hC B hB hk
        exact ⟨c, hc, success_le_prod hκ h⟩) hD F
    convert h
  · have he : Avoided Λ r k A = ⋃ C ∈ A, ⋃ S ∈ C.powerset.filter (fun S => k ≤ 4*S.card),
        {o | ∀ z ∈ cells r S, place Λ z ∉ (wiring Λ).component o} := by
      ext o
      simp only [Avoided, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter,
        Finset.mem_powerset, exists_prop, and_assoc]
    rw [he]
    refine (Wiring.openMass_biUnion_le hs _ _ _ _).trans (Finset.sum_le_sum fun C hC =>
      (Wiring.openMass_biUnion_le hs _ _ _ _).trans (Finset.sum_le_sum fun S hS => ?_))
    exact openMass_overlap hx hy hJ hg ((Scalar.cells_mono r (Finset.mem_powerset.mp
      (Finset.mem_filter.mp hS).1)).trans (hinside C hC)) a

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Frozen
end
