module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Prefix.Exchange
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Prefix.Stream

/-! Local updates on a finite string, with exact preservation of
the observation mass and the exchange symmetry of two copies. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Prefix

open Sparse Filter Finset
open scoped Classical

open WordJet Function

namespace Stream

variable {A Y : Type} [Fintype A] {n : ℕ}

def exchange (j : Fin n) (x y : Fin n → A) := update x j (y j)

def swap (j : Fin n) (t : (Fin n → A) × A) : (Fin n → A) × A :=
  (update t.1 j t.2, t.1 j)

omit [Fintype A] in
theorem twice (j : Fin n) : Involutive (swap (A := A) j) := by
  rintro ⟨x,y⟩
  simp only [swap, update_self, update_idem, update_eq_self]

/-- A single independent update of one coordinate from a prescribed
kernel depending only on an unchanged observation b. -/
def refresh (p : Law (Fin n → A)) (j : Fin n) (b : (Fin n → A) → Y)
    (κ : Y → A → ℝ) (x : Fin n → A) :=
  (∑ u, p.prob (update x j u)) * κ (b x) (x j)

variable {j : Fin n} {b : (Fin n → A) → Y} {κ : Y → A → ℝ}
    (p : Law (Fin n → A)) (hb : ∀ x u, b (update x j u) = b x)

theorem refresh_nonnegative (hk : ∀ y u, 0 ≤ κ y u) (x : Fin n → A) :
    0 ≤ refresh p j b κ x :=
  mul_nonneg (sum_nonneg fun _ _ => p.nonneg _) (hk _ _)

include hb in
theorem switch : Shield.Switch univ b (exchange j) := by
  refine ⟨fun _ _ _ _ => mem_univ _, fun x _ y _ => hb x (y j), ?_⟩
  intro x _ y _
  simp only [exchange, update_self, update_idem, update_eq_self]

include hb in
theorem preserved : Shield.Preserved univ b (exchange j) (refresh p j b κ) := by
  refine Shield.preserved_of_split (switch hb)
    (g := fun x => ∑ u, p.prob (update x j u)) (h := fun x => κ (b x) (x j))
    (fun _ _ => rfl) ?_ ?_
  · intro x _ y _ _
    simp only [exchange, update_idem]
  · intro x _ y _ he
    simp only [exchange, update_self, hb, he]

include hb in
/-- All tests of the unchanged observation have the same expectation
under the true law and the law after a fresh draw. -/
theorem stationary (hk : ∀ y, ∑ u, κ y u = 1) (W : Y → ℝ) :
    ∑ x, refresh p j b κ x * W (b x) = ∑ x, p.prob x * W (b x) := by
  let G (t : (Fin n → A) × A) := p.prob t.1 * κ (b t.1) t.2 * W (b t.1)
  calc
    _ = ∑ t, G (swap j t) := by
      rw [Fintype.sum_prod_type]
      simp only [refresh, G, swap, hb, sum_mul]
    _ = ∑ t, G t := (twice j).bijective.sum_comp G
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [G, ← sum_mul, ← mul_sum, hk, mul_one]

include hb in
theorem mass (hk : ∀ y, ∑ u, κ y u = 1) (x : Fin n → A) :
    Shield.mass univ p.prob b x = Shield.mass univ (refresh p j b κ) b x := by
  simpa only [Shield.mass, sum_filter, mul_ite, mul_zero, mul_one] using
    (stationary p hb hk (fun y => if y = b x then 1 else 0)).symm

variable (a : A) {L : ℕ → Type} (near : ∀ i, (Fin n → A) → L i)

omit [Fintype A] in
theorem old_update (i : ℕ) (hi : i < n) (x : Fin n → A) (u : A) :
    prefixAt a i (update x ⟨i,hi⟩ u) = prefixAt a i x := by
  ext k
  by_cases hk : k.val < i
  · have he : k ≠ (⟨i,hi⟩ : Fin n) := fun h => hk.ne (congrArg Fin.val h)
    simp only [prefixAt, ite_eq_left hk, update_of_ne he]
  simp only [prefixAt, ite_eq_right hk]

theorem local_old (i : ℕ) (x : Fin n → A) :
    (reading a near).old i x = near i (prefixAt a i x) := rfl

theorem local_joint (i : ℕ) (hi : i < n) (x : Fin n → A) :
    (reading a near).joint i x = (near i (prefixAt a i x),x ⟨i,hi⟩) := by
  change (near i (prefixAt a i (prefixAt a (i+1) x)),
    letter a i (prefixAt a (i+1) x)) = _
  rw [forget, letter, dite_eq_left hi]
  exact Prod.ext rfl (ite_eq_left (show i < i+1 from Nat.lt_succ_self _))

/-- If a one-site refresh already approximates the *whole* law, the
swap invariance and the old marginal need no additional proof. -/
theorem product {δ : ℝ}
    (h : ∀ i, ∀ hi : i < n, ∃ k : L i → A → ℝ, (∀ y u, 0 ≤ k y u) ∧
      (∀ y, ∑ u, k y u = 1) ∧
      ∑ x, |p.prob x - refresh p ⟨i,hi⟩ (fun z => near i (prefixAt a i z)) k x| ≤ δ) :
    (reading a near).Product p δ := by
  intro i hi
  change i < n at hi
  obtain ⟨k,hk,hn,hδ⟩ := h i hi
  let j : Fin n := ⟨i,hi⟩
  let f := fun z => near i (prefixAt a i z)
  have hf : ∀ x u, f (update x j u) = f x :=
    fun x u => congrArg (near i) (old_update a i hi x u)
  refine ⟨exchange j, refresh p j f k, ?_, switch hf, preserved p hf,
    refresh_nonnegative p hk, mass p hf hn, hδ⟩
  intro x y he
  change f x = f y at he
  refine ⟨old_update a i hi x _, ?_⟩
  rw [local_joint a near i hi, local_joint a near i hi]
  exact Prod.ext ((hf x _).trans he) (update_self j _ _)

end Stream

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Prefix
