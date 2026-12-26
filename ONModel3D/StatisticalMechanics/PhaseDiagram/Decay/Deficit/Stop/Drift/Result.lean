module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Rescale

/-! A full prefix bound and a division at all scales from the very same path cost. This
is the drift input for the common stop, including the groups of rows. See
positive/insert.md (4), (8), (9). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Cut

open Matrix Finset Schatten

variable {Ω : Type} [Fintype Ω] {T : Schatten.Tree Ω} {K : ℕ} {R C R' C' : Type}
  [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
  [Fintype R'] [Fintype C'] [DecidableEq R'] [DecidableEq C']
  {C₀ ζ : ℝ} {act : ℕ → Ω → Prop} {D : ℕ → Ω → Matrix R C ℝ} {a : Ω → ℝ}

/-- The division of a drift at every threshold and every scale. -/
def Divided (T : Schatten.Tree Ω) (K : ℕ) (ζ C₀ : ℝ) (act : ℕ → Ω → Prop)
    (D : ℕ → Ω → Matrix R C ℝ) (a : Ω → ℝ) : Prop :=
  ∀ t > 0, ∀ i : ℕ, ∃ (q : ℕ) (f : ℕ → Ω → Fin q),
    (q:ℝ) ≤ C₀ * (2^i)^(1/10000:ℝ) ∧ (∀ j < K, T.Known j (f j)) ∧
    (∀ ω, Row.Fibered fun j => f j ω) ∧ ∀ ω, a ω ^ 2 ≤ t → ∃ c : Fin q → ℝ,
      (∀ b, Row.Splits K (fun j => D j ω)
        (fun j => j < K ∧ live act j ω ∧ live act (j+1) ω ∧ f j ω = b ∧ f (j+1) ω = b) (c b)) ∧
      ∑ b, c b ^ 2 ≤ (2^i)^(-2*ζ) * t

theorem Divided.sandwich (h : Divided T K ζ C₀ act D a)
    {A : Matrix R R' ℝ} (hA : top A ≤ 1) {B : Matrix C C' ℝ} (hB : top B ≤ 1)
    {F : ℕ → Ω → Matrix R' C' ℝ}
    (hF : ∀ j < K, ∀ ω, live act j ω → F j ω = Aᵀ * D j ω * B) :
    Divided T K ζ C₀ act F a := by
  intro t ht i
  obtain ⟨q,f,h₁,h₂,h₃,h₄⟩ := h t ht i
  refine ⟨q,f,h₁,h₂,h₃,fun ω hω => ?_⟩
  obtain ⟨c,h₅,h₆⟩ := h₄ ω hω
  exact ⟨c,fun b => (splits_sandwich (h₅ b) hA hB).congr fun j hj =>
    ⟨hj,hF j hj.1 ω hj.2.1⟩,h₆⟩

theorem Divided.mono (h : Divided T K ζ C₀ act D a) {b : Ω → ℝ}
    (ha : ∀ ω, 0 ≤ a ω) (hb : ∀ ω, a ω ≤ b ω) : Divided T K ζ C₀ act D b := by
  intro t ht i
  obtain ⟨q,f,h₁,h₂,h₃,h₄⟩ := h t ht i
  exact ⟨q,f,h₁,h₂,h₃,fun ω hω => h₄ ω ((pow_le_pow_left₀ (ha ω) (hb ω) 2).trans hω)⟩

/-- The constants in the division are uniform in the insertion coefficient `c₀`, the
number of steps, and the spaces indexing the tables. -/
theorem divided_of_paid (n b : ℕ) {Cg s ζ θ γ : ℝ} (hCg : 1 ≤ Cg) (hs : 0 < s)
    (hs' : s * (n + b) ≤ 1/10000) (hθ : 0 ≤ θ) (hθ1 : θ < 1) (hγ : 0 ≤ γ)
    (hζ : 2 * ζ ≤ s * (γ * (1-θ) - θ * (n + b))) :
    ∃ C₀ l : ℝ, 0 < C₀ ∧ 0 < l ∧
      ∀ {Ω : Type} [Fintype Ω] {T : Schatten.Tree Ω} {K : ℕ} {R C : Type} [Fintype R] [Fintype C]
        [DecidableEq R] [DecidableEq C] {G : ℕ → ℕ} {fixed : ∀ M, ℕ → Fin (G M)} {c₀ : ℝ}
        {τ : Ω → ℕ} {act : ℕ → Ω → Prop} {F : Fin K → Ω → Matrix R C ℝ} {a : Ω → ℝ},
        0 < c₀ → (∀ M, 0 < M → (G M : ℝ) ≤ Cg * (M:ℝ)^b) → (∀ M, Row.Fibered (fixed M)) →
        (∀ ω, τ ω ≤ K) → (∀ k < K, ∀ ω, k < τ ω ↔ live act k ω) →
        Paid T K fixed θ c₀ γ τ n F a → ∀ {D : ℕ → Ω → Matrix R C ℝ},
        (∀ j : Fin K, ∀ ω, j.val < τ ω → D j ω = F j ω) →
        (∀ ω, Row.Splits K (fun j => D j ω) (· < τ ω) (c₀ * a ω)) ∧
        Divided T K ζ C₀ act D (fun ω => l * (c₀ * a ω)) := by
  obtain ⟨C₀,l,hC₀,hl,h⟩ := segments (c₀ := 1) n b hCg hs hs' hθ hθ1 hγ hζ
  refine ⟨C₀,l,hC₀,hl,fun {Ω} _ {T K R C} _ _ _ _ {G fixed c₀ τ act F a}
    hc hG hf hτ ha hP {D} he => ⟨hP.splits hθ hθ1.le hc.le hτ he,?_⟩⟩
  obtain ⟨S,hS,hF,h₁⟩ := hP.rescale hc
  intro t ht i
  obtain ⟨q,f,h₂,h₃,h₄,h₅⟩ := h (Fintype.card_fin n) hG hf S t ht i
  refine ⟨q,f,h₂,h₃,h₄,fun ω hω => ?_⟩
  have h₆ := mul_le_mul_of_nonneg_left (h₁ ω) hl.le
  have h₇ := mul_nonneg hl.le (sum_nonneg (s := univ) fun i _ => (S i).full_nonneg ω)
  obtain ⟨c,h₈,h₉⟩ := h₅ ω ((pow_le_pow_left₀ h₇ h₆ 2).trans hω)
  refine ⟨c,fun b => (h₈ b).congr fun j hj => ?_,h₉⟩
  have h₁₀ := (ha j hj.1 ω).mpr hj.2.1
  exact ⟨⟨hj.1,hj.2.2.2.1,not_not.mpr (hj.2.2.2.2.trans hj.2.2.2.1.symm)⟩,
    (he ⟨j,hj.1⟩ ω h₁₀).trans (hF ⟨j,hj.1⟩ ω h₁₀)⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Cut
end
