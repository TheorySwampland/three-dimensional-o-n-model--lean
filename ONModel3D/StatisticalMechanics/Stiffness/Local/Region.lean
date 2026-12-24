module

public import ONModel3D.StatisticalMechanics.Stiffness.Frozen.State
public import ONModel3D.StatisticalMechanics.Stiffness.Frozen.Conditional
public import ONModel3D.StatisticalMechanics.Stiffness.Local.Pin
import Mathlib.Tactic.Linarith

/-! The signs in a finite lattice region with positive exterior signs as a finite
Ising model on the sites of the region. The couplings are read on ordered pairs
of sites, and a bond that leaves the region adds its strength to the field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Local

open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open ConstructiveQFT.Model.Ising3D.ScalingLimit.DSS
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
open scoped Classical

variable {Λ : Finset Site} {J : LatticeBond → ℝ} {g : Site → ℝ} {F : (Site → Bool) → ℝ}

/-- The total strength of the bonds from `i` to `j` in the positive directions. -/
def pairs (Λ : Finset Site) (J : LatticeBond → ℝ) (i j : ↥Λ) : ℝ :=
  ∑ e ∈ incidentBonds Λ, if e.1 = i.val ∧ target e = j.val then J e else 0

/-- The field in a region with positive exterior signs. -/
def exterior (Λ : Finset Site) (J : LatticeBond → ℝ) (g : Site → ℝ) (i : ↥Λ) : ℝ :=
  g i.val + ∑ e ∈ incidentBonds Λ, ((if e.1 = i.val ∧ target e ∉ Λ then J e else 0) +
    if target e = i.val ∧ e.1 ∉ Λ then J e else 0)

theorem pairs_nonneg (hJ : ∀ e, 0 ≤ J e) (i j : ↥Λ) : 0 ≤ pairs Λ J i j :=
  Finset.sum_nonneg fun e _ => by split_ifs; exacts [hJ e, le_rfl]

theorem exterior_nonneg (hJ : ∀ e, 0 ≤ J e) (hg : ∀ x, 0 ≤ g x) (i : ↥Λ) :
    0 ≤ exterior Λ J g i := by
  refine add_nonneg (hg _) (Finset.sum_nonneg fun e _ => add_nonneg ?_ ?_) <;> split_ifs
  exacts [hJ e, le_rfl, hJ e, le_rfl]

/-- The signs of a region extended by positive signs. -/
def extend (b : ↥Λ → Bool) : Site → Bool := Frozen.merge (fun _ => true) b

theorem extend_in (b : ↥Λ → Bool) (i : ↥Λ) : extend b i.val = b i := Frozen.merge_in _ _ i.property

theorem extend_out (b : ↥Λ → Bool) {x : Site} (h : x ∉ Λ) : extend b x = true :=
  Frozen.merge_out _ _ h

theorem hamiltonian_region (Λ : Finset Site) (J : LatticeBond → ℝ) (g : Site → ℝ)
    (b : ↥Λ → Bool) :
    hamiltonian (pairs Λ J) (exterior Λ J g) b +
      ∑ e ∈ incidentBonds Λ, (if e.1 ∉ Λ ∧ target e ∉ Λ then J e else 0) =
        Frozen.energy Λ J g (extend b) := by
  have pick (f : ↥Λ → ℝ) (x : Site) (P : Prop) [Decidable P] (c : ℝ) :
      ∑ i : ↥Λ, (if x = i.val ∧ P then c else 0) * f i =
        if h : x ∈ Λ then (if P then c * f ⟨x, h⟩ else 0) else 0 := by
    by_cases h : x ∈ Λ
    · rw [Finset.sum_eq_single ⟨x, h⟩]
      · by_cases hP : P <;> simp [h, hP]
      · intro i _ hi
        have : x ≠ i.val := fun he => hi (Subtype.ext he.symm)
        simp [this]
      · simp
    · rw [Finset.sum_eq_zero]
      · simp [h]
      · intro i _
        have : x ≠ i.val := fun he => h (he ▸ i.property)
        simp [this]
  have h1 : ∑ i, ∑ j, pairs Λ J i j * sgn (b i) * sgn (b j) =
      ∑ e ∈ incidentBonds Λ, if e.1 ∈ Λ ∧ target e ∈ Λ then
        J e * (sign (extend b e.1) * sign (extend b (target e))) else 0 := by
    simp only [pairs, Finset.sum_mul]
    have hs (i : ↥Λ) : ∑ j : ↥Λ, ∑ e ∈ incidentBonds Λ,
        (if e.1 = i.val ∧ target e = j.val then J e else 0) * sgn (b i) * sgn (b j) =
        ∑ e ∈ incidentBonds Λ, ∑ j : ↥Λ,
          (if e.1 = i.val ∧ target e = j.val then J e else 0) * sgn (b i) * sgn (b j) :=
      Finset.sum_comm
    simp only [hs]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases hx : e.1 ∈ Λ
    · by_cases hy : target e ∈ Λ
      · rw [Finset.sum_eq_single ⟨e.1, hx⟩, Finset.sum_eq_single ⟨target e, hy⟩]
        · simp only [hx, hy, and_self, ite_true]
          rw [show extend b e.1 = b ⟨e.1, hx⟩ from extend_in b ⟨e.1, hx⟩,
            show extend b (target e) = b ⟨target e, hy⟩ from extend_in b ⟨target e, hy⟩, mul_assoc]
          rfl
        · intro j _ hj
          have : target e ≠ j.val := fun he => hj (Subtype.ext he.symm)
          simp [this]
        · simp
        · intro i _ hi
          have : e.1 ≠ i.val := fun he => hi (Subtype.ext he.symm)
          simp [this]
        · simp
      · have (j : ↥Λ) : target e ≠ j.val := fun he => hy (he ▸ j.property)
        simp [this, hy]
    · have (j : ↥Λ) : e.1 ≠ j.val := fun he => hx (he ▸ j.property)
      simp [this, hx]
  have h2 : ∑ i, exterior Λ J g i * sgn (b i) = ∑ x ∈ Λ, g x * sign (extend b x) +
      ∑ e ∈ incidentBonds Λ, ((if e.1 ∈ Λ ∧ target e ∉ Λ then J e * sign (extend b e.1) else 0) +
        if target e ∈ Λ ∧ e.1 ∉ Λ then J e * sign (extend b (target e)) else 0) := by
    simp only [exterior, add_mul, Finset.sum_mul, Finset.sum_add_distrib]
    congr 1
    · rw [← Finset.sum_coe_sort Λ]
      exact Finset.sum_congr rfl fun i _ => by rw [extend_in]; rfl
    · congr 1 <;> rw [Finset.sum_comm] <;> refine Finset.sum_congr rfl fun e _ => ?_
      · rw [pick (fun i => sgn (b i)) e.1 (target e ∉ Λ) (J e)]
        by_cases hx : e.1 ∈ Λ
        · by_cases hy : target e ∈ Λ
          · simp [hx, hy]
          · simp only [hx, hy, dite_true, not_false_eq_true, and_self, ite_true]
            rw [show extend b e.1 = b ⟨e.1, hx⟩ from extend_in b ⟨e.1, hx⟩]
            rfl
        · simp [hx]
      · rw [pick (fun i => sgn (b i)) (target e) (e.1 ∉ Λ) (J e)]
        by_cases hy : target e ∈ Λ
        · by_cases hx : e.1 ∈ Λ
          · simp [hx, hy]
          · simp only [hx, hy, dite_true, not_false_eq_true, and_self, ite_true]
            rw [show extend b (target e) = b ⟨target e, hy⟩ from extend_in b ⟨target e, hy⟩]
            rfl
        · simp [hy]
  rw [hamiltonian, h1, h2, Frozen.energy, add_comm (∑ x ∈ Λ, _) (∑ e ∈ incidentBonds Λ, _),
    ← add_assoc, ← Finset.sum_add_distrib, add_right_comm, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  have hs : sign true = 1 := rfl
  by_cases hx : e.1 ∈ Λ <;> by_cases hy : target e ∈ Λ <;>
    simp [hx, hy, extend_out, hs]

/-- Expectations with positive exterior signs are averages of the finite model. -/
theorem plus_eq_average (Λ : Finset Site) (J : LatticeBond → ℝ) (g : Site → ℝ)
    (F : (Site → Bool) → ℝ) :
    Frozen.plus Λ J g F = average (pairs Λ J) (exterior Λ J g) fun b => F (extend b) := by
  let c := ∑ e ∈ incidentBonds Λ, (if e.1 ∉ Λ ∧ target e ∉ Λ then J e else 0)
  have h (b : ↥Λ → Bool) : Real.exp (Frozen.energy Λ J g (extend b)) =
      mass (pairs Λ J) (exterior Λ J g) b * Real.exp c := by
    rw [← hamiltonian_region, Real.exp_add]
    rfl
  rw [Frozen.plus, Frozen.sample_eq, average, Frozen.partition]
  change (∑ b, F (extend b) * Real.exp (Frozen.energy Λ J g (extend b))) /
    (∑ b : ↥Λ → Bool, Real.exp (Frozen.energy Λ J g (extend b))) = _
  simp only [h, ← mul_assoc, ← Finset.sum_mul]
  rw [mul_div_mul_right _ _ (Real.exp_pos _).ne', part]
  congr 1
  · exact Finset.sum_congr (by congr!) fun b _ => mul_comm _ _
  · exact Finset.sum_congr (by congr!) fun b _ => rfl

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Local
end
