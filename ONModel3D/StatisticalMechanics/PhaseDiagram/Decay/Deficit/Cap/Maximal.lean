module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap.Split

/-! Jensen's inequality at the stopped endpoint and the matrix maximal estimate
for all low increments, slow/cap.md (4). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap

open Finset Matrix Schatten

open Table.Partition (size size_sq)

variable {W n : Type} [Fintype W] [Fintype n] {T : Schatten.Tree W} {H : ℕ}
    {M : ℕ → W → n → ℝ} {α β : W → ℕ} {on : W → Prop}

theorem outer_cond_le (T : Schatten.Tree W) (k : ℕ) (X : W → n → ℝ) (ω : W) :
    Below (vecMulVec (fun i => T.cond k (fun η => X η i) ω) (fun i => T.cond k (fun η => X η i) ω))
      (T.cond k (fun η => vecMulVec (X η) (X η)) ω) := by
  let A (η : W) : Matrix n Unit ℝ := of fun i _ => X η i
  have h := cond_mul_transpose_le (T := T) k A ω
  have e (η : W) : A η * (A η)ᵀ = vecMulVec (X η) (X η) := by
    ext
    simp [A,Matrix.mul_apply,vecMulVec_apply]
  have he (i) : T.cond k A ω i () = T.cond k (fun η => X η i) ω := by
    simp only [Tree.cond_apply,Matrix.sum_apply,Matrix.smul_apply,A,of_apply]
  have he' : T.cond k A ω * (T.cond k A ω)ᵀ =
      vecMulVec (fun i => T.cond k (fun η => X η i) ω) (fun i => T.cond k (fun η => X η i) ω) := by
    ext
    simp [Matrix.mul_apply,he,vecMulVec_apply]
  simp only [e,he'] at h
  exact h

omit [Fintype n] in
theorem Closed.incr (h : Closed T H M) (ha : Cut T H α) (hb : Cut T H β)
    (ho : ∀ ω η, T.same (α ω) ω η → on ω → on η)
    {ω : W} (hw : on ω) {k : ℕ} (hk : α ω ≤ k) (hk' : k ≤ β ω)
    {Z : W → n → ℝ} (hz : ∀ ω, on ω → ∀ i, Z ω i = M (β ω) ω i - M (α ω) ω i) (i : n) :
    T.cond k (fun η => Z η i) ω = M k ω i - M (α ω) ω i := by
  have he (η) (hs : T.same k ω η) : Z η i = M (β η) η i - M (α ω) ω i := by
    have hs' := T.anti hk hs
    rw [hz η (ho ω η hs' hw),ha.agree k ω η hs hk,h.known (α ω) (ha.le ω) ω η hs']
  rw [local_cond (Y := fun η => M (β η) η i - M (α ω) ω i) he,T.cond_sub,
    T.cond_const]
  exact congrArg (· - _) (h.cut_eq hb i hk')

/-- The common bound for the low increments, with an arbitrary event known at
the first endpoint. -/
def Maximal (c : ℝ) : Prop :=
  ∀ {W n : Type} [Fintype W] [Fintype n] [DecidableEq n] {T : Schatten.Tree W} {H : ℕ}
    {M : ℕ → W → n → ℝ} {α β : W → ℕ} {on : W → Prop},
    Closed T H M → Cut T H α → Cut T H β → (∀ ω η, T.same (α ω) ω η → on ω → on η) →
    ∀ D : ℝ, 0 ≤ D → (∀ ω, on ω → size (fun i => M (β ω) ω i - M (α ω) ω i)^2 ≤ D) →
    ∃ C : W → Matrix n n ℝ, (∀ ω, (C ω).PosSemidef) ∧ T.mixed 2000 (7/2) C ≤ c * D ∧
      ∀ ω, on ω → ∀ k, α ω ≤ k → k ≤ β ω →
        let x := fun i => M k ω i - M (α ω) ω i
        Below (vecMulVec x x) (C ω)

theorem maximal_exists : ∃ c ≥ (0:ℝ), Maximal c := by
  classical
  obtain ⟨c,hc,h⟩ := common_cond (p := 2000) (q := 7/2) (by norm_num) (by norm_num)
  refine ⟨c,hc,?_⟩
  intro W n _ _ _ T H M α β on hm ha hb ho D hd he
  let Z (ω : W) (i : n) := if on ω then M (β ω) ω i - M (α ω) ω i else 0
  have hz (ω) (hw : on ω) (i) : Z ω i = M (β ω) ω i - M (α ω) ω i := ite_eq_left hw
  have hbnd (ω) : Schatten.norm (7/2) (vecMulVec (Z ω) (Z ω)) ≤ D := by
    rw [norm_outer (by norm_num)]
    by_cases hw : on ω
    · rw [funext (hz ω hw)]
      exact he ω hw
    simpa [Z,hw,size_sq] using hd
  obtain ⟨C,hC,h₁,h₂⟩ := h T (fun ω => outer_pos (Z ω)) (H+1)
  refine ⟨C,hC,h₁.trans (mul_le_mul_of_nonneg_left ?_ hc),fun ω hw k hk hk' => ?_⟩
  · exact Tree.moment_le_of_le (by norm_num) (fun ω => by
      rw [abs_of_nonneg (norm_nonneg _ _)]
      exact hbnd ω) hd
  have he' := (outer_cond_le T k Z ω).trans (h₂ k (Nat.lt_succ_of_le (hk'.trans (hb.le ω))) ω)
  rwa [funext (hm.incr ha hb ho hw hk hk' hz)] at he'

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap
end
