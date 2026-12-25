module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Remainder
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Halt
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Stretch

/-! The divided drift of the pair tables up to the common stop, from finitely many terms on other
rows and columns and a remainder of every step, positive/insert.md (8), (9). It is the field
`segments` of a group of rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Cut

open Matrix Finset Schatten

/-- A term between two contractions. -/
def Term.sandwich {Ω : Type} [Fintype Ω] {T : Schatten.Tree Ω} {K : ℕ} {R C R' C' : Type} [Fintype R]
    [Fintype C] [DecidableEq R] [DecidableEq C] [Fintype R'] [Fintype C'] [DecidableEq R']
    [DecidableEq C'] {G : ℕ → ℕ} {fixed : ∀ M, ℕ → Fin (G M)} {θ c₀ γ : ℝ}
    (S : Term T K R C fixed θ c₀ γ) {A : Matrix R R' ℝ} (hA : top A ≤ 1) {B : Matrix C C' ℝ}
    (hB : top B ≤ 1) : Term T K R' C' fixed θ c₀ γ where
  drift := fun j ω => Aᵀ * S.drift j ω * B
  clock := S.clock
  size := S.size
  full := S.full
  known := S.known
  clock_nonneg := S.clock_nonneg
  size_nonneg := S.size_nonneg
  full_nonneg := S.full_nonneg
  splits := fun ω J hJ => splits_sandwich (S.splits ω J hJ) hA hB
  small := S.small

/-- The division of the drift for every threshold and every scale. -/
theorem divided_drift (n a : ℕ) {Cg s ζ θ γ : ℝ} (hCg : 1 ≤ Cg) (hs : 0 < s)
    (hs' : s * ((n+1 : ℕ) + (a+1 : ℕ)) ≤ 1/10000) (hθ : 0 ≤ θ) (hθ1 : θ < 1) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hζ : 2 * ζ ≤ s * (γ * (1-θ) - θ * ((n+1 : ℕ) + (a+1 : ℕ)))) {c₀ : ℝ} (hc : 1 ≤ c₀) :
    ∃ C₀ l : ℝ, 0 < C₀ ∧ 0 < l ∧
      ∀ {Ω : Type} [Fintype Ω] {T : Schatten.Tree Ω} {K : ℕ} {R C ι m X : Type} [Fintype R] [Fintype C]
        [DecidableEq R] [DecidableEq C] [Fintype ι] [Fintype m] [DecidableEq m] {G : ℕ → ℕ}
        {fixed : ∀ M, ℕ → Fin (G M)}, Fintype.card ι = n → (∀ M, 0 < M → (G M : ℝ) ≤ Cg * (M:ℝ)^a) →
        (∀ M, Row.Fibered (fixed M)) → ∀ (S : ι → Term T K R C (refined fixed K) θ c₀ γ)
        {A : Matrix R m ℝ} {B : Matrix C m ℝ}, top A ≤ 1 → top B ≤ 1 →
        ∀ (e : m → ℕ) (c c' : m → ℝ) (p : m → X) (F : ℕ → Ω → X → X → ℝ) (act : ℕ → Ω → Prop)
          (D : ℕ → Ω → Matrix m m ℝ) {r₀ : ℝ}, 0 ≤ r₀ → (∀ j < K, ∀ ω, norm 4 (D j ω) ≤ r₀) →
          (∀ j < K, ∀ ω, live act j ω → raise e c c' p j (F j ω) =
            Aᵀ * (∑ i, (S i).drift j ω) * B + D j ω) →
          ∀ t > 0, ∀ i : ℕ, ∃ (q : ℕ) (f : ℕ → Ω → Fin q),
            (q:ℝ) ≤ C₀ * (2^i)^(1/10000:ℝ) ∧ (∀ j < K, T.Known j (f j)) ∧
            (∀ ω, Row.Fibered fun j => f j ω) ∧
            ∀ ω, (l * (∑ i, (S i).full ω + K * r₀))^2 ≤ t → ∃ c'' : Fin q → ℝ,
              (∀ b, Row.Splits K (fun j => raise e c c' p j (F j ω))
                (fun j => j < K ∧ live act j ω ∧ live act (j+1) ω ∧ f j ω = b ∧ f (j+1) ω = b) (c'' b)) ∧
              ∑ b, c'' b ^ 2 ≤ (2^i)^(-2*ζ) * t := by
  obtain ⟨C₀,l,hC₀,hl,h⟩ := segments (θ := θ) (γ := γ) (c₀ := c₀) (n+1) (a+1) (Cg := 2*Cg) (by linarith)
    hs hs' hθ hθ1 hγ hζ
  refine ⟨C₀,l,hC₀,hl,fun {Ω} _ {T K R C ι m X} _ _ _ _ _ _ _ {G fixed} hι hG hfix S {A B} hA hB e c c' p F
    act D {r₀} hr hD hF t ht i => ?_⟩
  let S' : Option ι → Term T K m m (refined fixed K) θ c₀ γ := fun o =>
    o.elim (remainderTerm T (refined fixed K) hθ hθ1.le hc hγ1
      (fun M hM i e hie he h => equal_close hM hie he (refined_eq h).2) D hr hD) fun i =>
        (S i).sandwich hA hB
  have hG' (M : ℕ) (hM : 0 < M) : ((G M * (M+1) : ℕ) : ℝ) ≤ 2 * Cg * (M:ℝ)^(a+1) := by
    have h₁ : (1:ℝ) ≤ M := by exact_mod_cast hM
    have h₂ := hG M hM
    have h₃ : (0:ℝ) ≤ Cg * (M:ℝ)^a := by positivity
    push_cast
    rw [pow_succ]
    have h₄ : (M:ℝ) + 1 ≤ 2 * M := by linarith
    have h₅ := mul_le_mul h₂ h₄ (by positivity) h₃
    linarith
  obtain ⟨q,f,h₁,h₂,h₃,h₄⟩ := h (ι := Option ι) (by rw [Fintype.card_option,hι]) hG'
    (refined_fibered hfix K) S' t ht i
  refine ⟨q,f,h₁,h₂,h₃,fun ω hω => ?_⟩
  have hfull : ∑ o, (S' o).full ω = ∑ i, (S i).full ω + K * r₀ := by
    rw [Fintype.sum_option,add_comm]
    rfl
  obtain ⟨c'',h₅,h₆⟩ := h₄ ω (by rwa [hfull])
  refine ⟨c'',fun b => (h₅ b).congr fun j hj => ⟨⟨hj.1,hj.2.2.2.1,?_⟩,?_⟩,h₆⟩
  · exact not_not.mpr (hj.2.2.2.2.trans hj.2.2.2.1.symm)
  · rw [hF j hj.1 ω hj.2.1,Fintype.sum_option,Matrix.mul_sum,Matrix.sum_mul,add_comm]
    rfl

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Cut
end
