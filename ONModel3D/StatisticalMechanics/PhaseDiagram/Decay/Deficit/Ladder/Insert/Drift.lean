module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert.Window

/-! The prefix products of low tables with the current tables, and their restrictions to
pairs of windows, as contractions and double insertions with labels. See positive/insert.md, the
sections on the drift, and positive/creation.md (4), (5). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert

open Matrix Finset Schatten

variable {V O C : Type} [Fintype V] [DecidableEq V] {b b' n : ℕ} (Λ : Scale V)
  [Fintype O] [DecidableEq O] [Fintype C] [DecidableEq C]

/-- The prefixes of the contraction of a low table with a noise matrix. -/
def driftTable (time : O → ℕ) (K : Matrix O (Fin b → V) ℝ) (H : Matrix (O × Old V n) C ℝ)
    (q : Split V b n) (i : ℕ × C) : ℝ :=
  ∑ o with time o ≤ i.1, K o q.2.1 * H (o,⟨q.1,q.2.2⟩) i.2

/-- The prefixes of the product of two low tables with the current tables. -/
def twinTable (time : O → ℕ) (K : Matrix O (Fin b → V) ℝ) (L : Matrix O (Fin b' → V) ℝ)
    (G : O → Matrix (Old V n) C ℝ) (q : Split V (b+b') n) (i : ℕ × C) : ℝ :=
  ∑ o with time o ≤ i.1, K o (fun a => q.2.1 (Fin.castAdd b' a)) *
    L o (fun a => q.2.1 (Fin.natAdd b a)) * G o ⟨q.1,q.2.2⟩ i.2

/-- The rows of a prefix family can be renamed. -/
theorem cost_rows {k k' : Type} [Fintype k] [DecidableEq k] [Fintype k'] [DecidableEq k']
    (e : k' ≃ k) {Z : ℕ → Matrix k C ℝ} {c : ℝ} (h : Schatten.Cost Z c) :
    Schatten.Cost (fun s => (Z s).submatrix e id) c := by
  have h1 : top (gather (fun _ : Unit => e) fun _ _ => 1) ≤ 1 := by
    refine (top_gather (r := 1) (c := 1) zero_le_one zero_le_one (fun z => ?_) fun w => ?_).trans ?_
    · simp
    · simp
    · simp
  have h2 : 0 ≤ c := (cost_balance h).1
  have h3 := (cost_act (gather (fun _ : Unit => e) fun _ _ => 1) h).mono
    (mul_le_of_le_one_left h2 h1)
  refine (congrArg (fun Z => Schatten.Cost Z c) (funext fun s => Matrix.ext fun z j => ?_)).mp h3
  rw [Matrix.mul_apply, gather_apply]
  simp

omit [Fintype V] [DecidableEq V] [DecidableEq O] [Fintype C] [DecidableEq C] in
theorem blocks_drift (w : ℕ) (a : Fin b) (s : Fin 2) (δ : Fin 3) (time : O → ℕ)
    (K : Matrix O (Fin b → V) ℝ) (H : Matrix (O × Old V n) C ℝ) (t : ℕ) :
    (Matrix.of fun q j => blocks Λ w a s δ (driftTable time K H) q (t,j)) =
      (contract K H (newLabel Λ w a δ) (oldLabel Λ w s) time t).submatrix (splitEquiv V b n) id := by
  refine Matrix.ext fun q c => ?_
  simp only [of_apply, blocks, block_label, driftTable, submatrix_apply, contract, id]
  change (if _ then _ else 0) = ∑ o with time o ≤ t, K o q.2.1 *
    if oldLabel Λ w s ⟨q.1,q.2.2⟩ = newLabel Λ w a δ q.2.1 then H (o,⟨q.1,q.2.2⟩) c else 0
  split_ifs <;> simp

omit [DecidableEq O] in
theorem cost_drift {w : ℕ} {a : Fin b} {s : Fin 2} {δ : Fin 3} {time : O → ℕ}
    {K : Matrix O (Fin b → V) ℝ} {H : Matrix (O × Old V n) C ℝ} {c : ℝ}
    (h : Schatten.Cost (contract K H (newLabel Λ w a δ) (oldLabel Λ w s) time) c) :
    (prefixCosting C).le (blocks Λ w a s δ (driftTable time K H)) c := by
  have h1 := cost_rows (splitEquiv V b n) h
  refine (congrArg (fun Z => Schatten.Cost Z c) (funext fun t => ?_)).mpr h1
  exact blocks_drift Λ w a s δ time K H t

omit [DecidableEq O] in
theorem cost_drift_free (time : O → ℕ) (K : Matrix O (Fin b → V) ℝ)
    (H : Matrix (O × Old V n) C ℝ) :
    (prefixCosting C).le (driftTable time K H) (norm 4 K * norm 4 H) :=
  cost_rows (splitEquiv V b n) (contract_free K H time)

/-- The rows of the split tables with two groups of new slots. -/
def twinEquiv (V : Type) (b b' n : ℕ) :
    Split V (b+b') n ≃ (Fin b → V) × (Fin b' → V) × Old V n where
  toFun q := (fun a => q.2.1 (Fin.castAdd b' a), fun a => q.2.1 (Fin.natAdd b a), ⟨q.1,q.2.2⟩)
  invFun q := ⟨q.2.2.1, (Fin.append q.1 q.2.1, q.2.2.2)⟩
  left_inv q := by
    obtain ⟨k,x,y⟩ := q
    simp only [Fin.append_castAdd_natAdd]
  right_inv q := by
    simp

/-- The same with the groups exchanged. -/
def twinEquiv' (V : Type) (b b' n : ℕ) :
    Split V (b+b') n ≃ (Fin b' → V) × (Fin b → V) × Old V n :=
  (twinEquiv V b b' n).trans ((Equiv.prodAssoc _ _ _).symm.trans
    ((Equiv.prodCongr (Equiv.prodComm _ _) (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)))

omit [DecidableEq O] in
theorem cost_twin_first {w : ℕ} {a : Fin b} {s : Fin 2} {δ : Fin 3} {time : O → ℕ}
    {K : Matrix O (Fin b → V) ℝ} {L : Matrix O (Fin b' → V) ℝ} {G : O → Matrix (Old V n) C ℝ}
    {c : ℝ} (h : Schatten.Cost (insertTwo K L G (newLabel Λ w a δ) (oldLabel Λ w s) time) c) :
    (prefixCosting C).le (blocks Λ w (Fin.castAdd b' a) s δ (twinTable time K L G)) c := by
  have h1 := cost_rows (twinEquiv V b b' n) h
  refine (congrArg (fun Z => Schatten.Cost Z c) (funext fun t => Matrix.ext fun q j => ?_)).mpr h1
  simp only [of_apply, blocks, block_label, twinTable, submatrix_apply, insertTwo, id]
  change (if oldLabel Λ w s ⟨q.1,q.2.2⟩ = newLabel Λ w a δ (fun a => q.2.1 (Fin.castAdd b' a))
    then _ else 0) = ∑ o with time o ≤ t, K o (fun a => q.2.1 (Fin.castAdd b' a)) *
      L o (fun a => q.2.1 (Fin.natAdd b a)) * if oldLabel Λ w s ⟨q.1,q.2.2⟩ =
        newLabel Λ w a δ (fun a => q.2.1 (Fin.castAdd b' a)) then G o ⟨q.1,q.2.2⟩ j else 0
  split_ifs <;> simp

omit [DecidableEq O] in
theorem cost_twin_second {w : ℕ} {a : Fin b'} {s : Fin 2} {δ : Fin 3} {time : O → ℕ}
    {K : Matrix O (Fin b → V) ℝ} {L : Matrix O (Fin b' → V) ℝ} {G : O → Matrix (Old V n) C ℝ}
    {c : ℝ} (h : Schatten.Cost (insertTwo L K G (newLabel Λ w a δ) (oldLabel Λ w s) time) c) :
    (prefixCosting C).le (blocks Λ w (Fin.natAdd b a) s δ (twinTable time K L G)) c := by
  have h1 := cost_rows (twinEquiv' V b b' n) h
  refine (congrArg (fun Z => Schatten.Cost Z c) (funext fun t => Matrix.ext fun q j => ?_)).mpr h1
  simp only [of_apply, blocks, block_label, twinTable, submatrix_apply, insertTwo, id]
  change (if oldLabel Λ w s ⟨q.1,q.2.2⟩ = newLabel Λ w a δ (fun a => q.2.1 (Fin.natAdd b a))
    then _ else 0) = ∑ o with time o ≤ t, L o (fun a => q.2.1 (Fin.natAdd b a)) *
      K o (fun a => q.2.1 (Fin.castAdd b' a)) * if oldLabel Λ w s ⟨q.1,q.2.2⟩ =
        newLabel Λ w a δ (fun a => q.2.1 (Fin.natAdd b a)) then G o ⟨q.1,q.2.2⟩ j else 0
  split_ifs
  · exact sum_congr rfl fun o _ => by ring
  · simp

theorem cost_twin_free (time : O → ℕ) (K : Matrix O (Fin b → V) ℝ) (L : Matrix O (Fin b' → V) ℝ)
    (G : O → Matrix (Old V n) C ℝ) {B : ℝ} (hb : 0 ≤ B) (hB : ∀ o, norm 4 (G o) ≤ B) :
    (prefixCosting C).le (twinTable time K L G) (norm 4 L * (norm 4 K * B)) :=
  cost_rows (twinEquiv V b b' n) (insert_two_free K L G time hb hB)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert
end
