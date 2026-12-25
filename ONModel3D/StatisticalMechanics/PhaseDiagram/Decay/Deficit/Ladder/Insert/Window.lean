module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert.Total
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Create.Result
import Mathlib.Algebra.Order.Star.Real

/-! Products of a low table with the current tables, with observation rows, and their
restrictions to pairs of windows as insertions with labels. See positive/insert.md, the section on
the gain of a single operator, and positive/creation.md (2), (3). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert

open Matrix Finset Schatten

variable {V O C : Type} [Fintype V] [DecidableEq V] {b n : ℕ} (Λ : Scale V)

/-- The tables of all orders. -/
abbrev Old (V : Type) (n : ℕ) : Type := Σ k : Fin n, (Fin k.val → V)

/-- The label of the new slots: the window of the slot `a`, moved by the offset. -/
def newLabel (w : ℕ) (a : Fin b) (δ : Fin 3) (x : Fin b → V) : Fin (Λ.T / w + 4) :=
  ⟨Λ.height (x a) / w + δ.val, by
    have h1 := Nat.div_le_div_right (c := w) (Λ.height_le (x a))
    have h2 := δ.isLt
    omega⟩

/-- The label of the old slots: the window of the slot `s`. -/
def oldLabel (w : ℕ) (s : Fin 2) (y : Old V n) : Fin (Λ.T / w + 4) :=
  if hs : s.val < y.1.val then ⟨Λ.height (y.2 ⟨s.val,hs⟩) / w + 1, by
    have h1 := Nat.div_le_div_right (c := w) (Λ.height_le (y.2 ⟨s.val,hs⟩))
    omega⟩
  else ⟨Λ.T / w + 3, by omega⟩

omit [Fintype V] [DecidableEq V] in
theorem block_label (w : ℕ) (a : Fin b) (s : Fin 2) (δ : Fin 3) (k : Fin n)
    (g : (Fin b → V) × (Fin k.val → V) → ℝ) (q : (Fin b → V) × (Fin k.val → V)) :
    block Λ w a s δ g q = if oldLabel Λ w s ⟨k,q.2⟩ = newLabel Λ w a δ q.1 then g q else 0 := by
  rw [block, oldLabel, newLabel]
  by_cases hs : s.val < k.val
  · rw [dite_eq_left hs, dite_eq_left hs]
    simp only [Fin.mk.injEq]
  · rw [dite_eq_right hs, dite_eq_right hs, ite_eq_right]
    intro h
    have h1 := Nat.div_le_div_right (c := w) (Λ.height_le (q.1 a))
    have h2 := δ.isLt
    have h3 := Fin.mk.inj h
    omega

theorem eigenvalues_congr {m : Type} [Fintype m] [DecidableEq m] {A B : Matrix m m ℝ} (h : A = B)
    (hA : A.IsHermitian) (hB : B.IsHermitian) : hA.eigenvalues = hB.eigenvalues := by
  subst h; rfl

/-- The Schatten norms only depend on the Gram matrix of the columns. -/
theorem norm_congr {m m' c : Type} [Fintype m] [Fintype m'] [Fintype c] [DecidableEq c]
    {M : Matrix m c ℝ} {N : Matrix m' c ℝ} (h : Mᵀ * M = Nᵀ * N) (p : ℝ) :
    norm p M = norm p N := by
  have h1 : Mᴴ * M = Nᴴ * N := h
  have h2 (i : c) : singular M i = singular N i := by
    rw [singular, singular, eigenvalues_congr h1 _ (isHermitian_conjTranspose_mul_self N)]
  simp only [Schatten.norm, h2]

theorem norm_rows {m m' c : Type} [Fintype m] [Fintype m'] [Fintype c] [DecidableEq c]
    (e : m' ≃ m) (M : Matrix m c ℝ) (p : ℝ) : norm p (M.submatrix e id) = norm p M := by
  refine norm_congr ?_ p
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.mul_apply, transpose_apply, submatrix_apply, id]
  exact Equiv.sum_comp e fun x => M x i * M x j

/-- The rows of the split tables. -/
def splitEquiv (V : Type) (b n : ℕ) : Split V b n ≃ (Fin b → V) × Old V n where
  toFun q := (q.2.1, ⟨q.1, q.2.2⟩)
  invFun q := ⟨q.2.1, (q.1, q.2.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The table `K_o(x) G_o(y,c)` with the observation `o` on the side of the new slots. -/
def sameTable (K : Matrix O (Fin b → V) ℝ) (G : O → Matrix (Old V n) C ℝ) (q : Split V b n)
    (i : O × C) : ℝ := K i.1 q.2.1 * G i.1 ⟨q.1,q.2.2⟩ i.2

/-- The table `K_o(x) G_o(x',y)` with the observation `o` on the other side. -/
def otherTable (K : Matrix O (Fin b → V) ℝ) (G : O → Matrix C (Old V n) ℝ) (q : Split V b n)
    (i : Unit × (O × C)) : ℝ := K i.2.1 q.2.1 * G i.2.1 i.2.2 ⟨q.1,q.2.2⟩

omit [Fintype V] [DecidableEq V] in
theorem blocks_same (w : ℕ) (a : Fin b) (s : Fin 2) (δ : Fin 3) (K : Matrix O (Fin b → V) ℝ)
    (G : O → Matrix (Old V n) C ℝ) : observed (blocks Λ w a s δ (sameTable K G)) =
      (insertSame K G (newLabel Λ w a δ) (oldLabel Λ w s)).submatrix
        (Equiv.prodCongr (Equiv.refl O) (splitEquiv V b n)) id := by
  refine Matrix.ext fun q c => ?_
  simp only [observed, of_apply, blocks, block_label, sameTable, submatrix_apply, insertSame, id]
  change (if _ then _ else 0) = K q.1 q.2.2.1 * if oldLabel Λ w s ⟨q.2.1,q.2.2.2⟩ =
    newLabel Λ w a δ q.2.2.1 then G q.1 ⟨q.2.1,q.2.2.2⟩ c else 0
  split_ifs <;> simp

omit [Fintype V] [DecidableEq V] in
theorem observed_same (K : Matrix O (Fin b → V) ℝ) (G : O → Matrix (Old V n) C ℝ) :
    observed (sameTable K G) = (Matrix.of fun (p : O × (Fin b → V) × Old V n) (y : C) =>
      K p.1 p.2.1 * G p.1 p.2.2 y).submatrix
        (Equiv.prodCongr (Equiv.refl O) (splitEquiv V b n)) id := rfl

omit [Fintype V] [DecidableEq V] in
theorem blocks_other (w : ℕ) (a : Fin b) (s : Fin 2) (δ : Fin 3) (K : Matrix O (Fin b → V) ℝ)
    (G : O → Matrix C (Old V n) ℝ) : observed (blocks Λ w a s δ (otherTable K G)) =
      (insertOther K G (newLabel Λ w a δ) (oldLabel Λ w s))ᵀ.submatrix
        ((Equiv.punitProd _).trans (splitEquiv V b n)) id := by
  refine Matrix.ext fun q c => ?_
  simp only [observed, of_apply, blocks, block_label, otherTable, submatrix_apply, insertOther, id,
    transpose_apply]
  change (if _ then _ else 0) = K c.1 q.2.2.1 * if oldLabel Λ w s ⟨q.2.1,q.2.2.2⟩ =
    newLabel Λ w a δ q.2.2.1 then G c.1 c.2 ⟨q.2.1,q.2.2.2⟩ else 0
  split_ifs <;> simp

omit [Fintype V] [DecidableEq V] in
theorem observed_other (K : Matrix O (Fin b → V) ℝ) (G : O → Matrix C (Old V n) ℝ) :
    observed (otherTable K G) = (Matrix.of fun (p : O × C) (q : (Fin b → V) × Old V n) =>
      K p.1 q.1 * G p.1 p.2 q.2)ᵀ.submatrix ((Equiv.punitProd _).trans (splitEquiv V b n)) id := rfl

variable [Fintype O] [DecidableEq O] [Fintype C] [DecidableEq C]

omit [DecidableEq V] [DecidableEq O] in
/-- The norm of a windowed table with the observation on the same side. -/
theorem norm_same (w : ℕ) (a : Fin b) (s : Fin 2) (δ : Fin 3) (K : Matrix O (Fin b → V) ℝ)
    (G : O → Matrix (Old V n) C ℝ) (p : ℝ) : norm p (observed (blocks Λ w a s δ (sameTable K G))) =
      norm p (insertSame K G (newLabel Λ w a δ) (oldLabel Λ w s)) := by
  rw [blocks_same, norm_rows]

/-- The norm of a windowed table with the observation on the other side. -/
theorem norm_other (w : ℕ) (a : Fin b) (s : Fin 2) (δ : Fin 3) (K : Matrix O (Fin b → V) ℝ)
    (G : O → Matrix C (Old V n) ℝ) {p : ℝ} (hp : 1 ≤ p) :
    norm p (observed (blocks Λ w a s δ (otherTable K G))) =
      norm p (insertOther K G (newLabel Λ w a δ) (oldLabel Λ w s)) := by
  rw [blocks_other, norm_rows, Schatten.norm_transpose hp]

omit [DecidableEq O] in
theorem norm_same_free (K : Matrix O (Fin b → V) ℝ) (G : O → Matrix (Old V n) C ℝ) {B : ℝ}
    (hb : 0 ≤ B) (hB : ∀ o, norm 4 (G o) ≤ B) :
    norm 4 (observed (sameTable K G)) ≤ norm 2 K * B := by
  rw [observed_same, norm_rows]
  exact insert_same_free K G hb hB

theorem norm_other_free (K : Matrix O (Fin b → V) ℝ) (G : O → Matrix C (Old V n) ℝ) {B : ℝ}
    (hb : 0 ≤ B) (hB : ∀ o, norm 4 (G o) ≤ B) :
    norm 4 (observed (otherTable K G)) ≤ norm 4 K * B := by
  rw [observed_other, norm_rows, Schatten.norm_transpose (p := 4) (by norm_num)]
  exact insert_other_free K G hb hB

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert
end
