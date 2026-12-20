module

public import ONModel3D.Definition
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Logic.Equiv.Prod

/-! Dyadic blocks for longitudinal-zero/sparse.md, lines 3–7, 46–48 and 83.
The level specifies the number of blocks per axis by its power of two.
Levels beyond the lattice resolution still separate all sites. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse

/-- Lattice coordinates in the half-open cube of side `2 ^ n`. -/
abbrev Cell (n : ℕ) := Fin 3 → Fin (2 ^ n)

theorem card_cell (n : ℕ) : Fintype.card (Cell n) = (2 ^ n) ^ 3 := by
  simp [Cell]

def site (n : ℕ) (i : Cell n) : Site := fun k => ((i k).val : ℤ)

theorem site_injective (n : ℕ) : Function.Injective (site n) := by
  intro i i' h
  funext k
  exact Fin.ext (Int.ofNat_inj.mp (congrFun h k))

/-- Index of the dyadic block containing a site. The divisor is one for `n ≤ j`. -/
def bucket (n j : ℕ) (i : Cell n) : Cell j := fun k =>
  ⟨(i k).val / 2 ^ (n - j), by
    apply (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0 < 2))).mpr
    rw [← pow_add]
    exact (i k).isLt.trans_le (Nat.pow_le_pow_right (by decide) (by omega))⟩

theorem bucket_val (n j : ℕ) (i : Cell n) (k : Fin 3) :
    (bucket n j i k).val = (i k).val / 2 ^ (n - j) := rfl

theorem bucket_self (n : ℕ) : bucket n n = id := by
  funext i k
  apply Fin.ext
  simp only [bucket_val, Nat.sub_self, pow_zero, Nat.div_one, id_eq]

theorem bucket_self_apply (n : ℕ) (i : Cell n) : bucket n n i = i :=
  congrFun (bucket_self n) i

theorem bucket_nested (n : ℕ) {j k : ℕ} (h : j ≤ k) :
    ∀ i i' : Cell n, bucket n k i = bucket n k i' → bucket n j i = bucket n j i' := by
  intro i i' hi
  funext l
  apply Fin.ext
  have hl := congrArg Fin.val (congrFun hi l)
  simp only [bucket_val] at hl
  have hpow : (2 : ℕ) ^ (n - j) = 2 ^ (n - k) * 2 ^ (n - j - (n - k)) := by
    rw [← pow_add, Nat.add_sub_of_le (Nat.sub_le_sub_left h n)]
  simp only [bucket_val, hpow, ← Nat.div_div_eq_div_mul, hl]

theorem bucket_injective {n j : ℕ} (h : n ≤ j) : Function.Injective (bucket n j) := by
  intro i i' hi
  simpa only [bucket_self_apply] using bucket_nested n h i i' hi

variable {j n : ℕ}

/-- Split a site into the block index and its coordinates within the block. -/
def cellEquiv (h : j ≤ n) : Cell n ≃ Cell j × Cell (n - j) :=
  let e : Fin (2 ^ n) ≃ Fin (2 ^ j) × Fin (2 ^ (n - j)) :=
    (finCongr (by rw [← pow_add, Nat.add_sub_of_le h])).trans finProdFinEquiv.symm
  (Equiv.piCongrRight (fun _ : Fin 3 => e)).trans (Equiv.arrowProdEquivProdArrow _ _ _)

theorem cellEquiv_fst (h : j ≤ n) (i : Cell n) : (cellEquiv h i).1 = bucket n j i := rfl

theorem cellEquiv_snd_val (h : j ≤ n) (i : Cell n) (k : Fin 3) :
    ((cellEquiv h i).2 k).val = (i k).val % 2 ^ (n - j) := rfl

theorem bucket_cellEquiv_symm (h : j ≤ n) (a : Cell j) (b : Cell (n - j)) :
    bucket n j ((cellEquiv h).symm (a, b)) = a := by
  rw [← cellEquiv_fst h, Equiv.apply_symm_apply]

theorem site_cellEquiv_symm (h : j ≤ n) (a : Cell j) (b : Cell (n - j)) :
    site n ((cellEquiv h).symm (a, b)) =
      (2 ^ (n - j) : ℕ) • site j a + site (n - j) b := by
  funext k
  change (((b k).val + 2 ^ (n - j) * (a k).val : ℕ) : ℤ) =
    (2 ^ (n - j) : ℕ) • ((a k).val : ℤ) + ((b k).val : ℤ)
  rw [Nat.cast_add, Nat.cast_mul, nsmul_eq_mul, add_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse
