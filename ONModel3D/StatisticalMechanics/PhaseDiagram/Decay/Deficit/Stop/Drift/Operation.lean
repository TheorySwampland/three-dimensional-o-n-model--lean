module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Paid

/-! Combining terms from different insertions, their transposes, and endpoint contractions.
All operations preserve the number of terms. See positive/insert.md (8). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Cut

open Matrix Finset Schatten

variable {Ω : Type} [Fintype Ω] {T : Schatten.Tree Ω} {K : ℕ} {R C R' C' : Type}
  [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
  [Fintype R'] [Fintype C'] [DecidableEq R'] [DecidableEq C']
  {G : ℕ → ℕ} {fixed : ∀ M, ℕ → Fin (G M)} {θ c₀ c₁ γ : ℝ}

/-- Enlarging the common numerical coefficient of an insertion. -/
def Term.weaken (S : Term T K R C fixed θ c₀ γ) (hc : c₀ ≤ c₁) :
    Term T K R C fixed θ c₁ γ where
  drift := S.drift
  clock := S.clock
  size := S.size
  full := S.full
  known := S.known
  clock_nonneg := S.clock_nonneg
  size_nonneg := S.size_nonneg
  full_nonneg := S.full_nonneg
  splits ω J hJ := (S.splits ω J hJ).mono (mul_le_mul_of_nonneg_right hc
    (mul_nonneg (Real.rpow_nonneg (S.size_nonneg ω J) _) (Real.rpow_nonneg (S.full_nonneg ω) _)))
  small := S.small

/-- Reading the split in the opposite orientation. -/
def Term.transpose (S : Term T K R C fixed θ c₀ γ) : Term T K C R fixed θ c₀ γ where
  drift j ω := (S.drift j ω)ᵀ
  clock := S.clock
  size := S.size
  full := S.full
  known := S.known
  clock_nonneg := S.clock_nonneg
  size_nonneg := S.size_nonneg
  full_nonneg := S.full_nonneg
  splits ω J hJ := (S.splits ω J hJ).transpose
  small := S.small

variable {τ : Ω → ℕ} {n : ℕ} {F : Fin K → Ω → Matrix R C ℝ} {a : Ω → ℝ}

theorem Paid.weaken (h : Paid T K fixed θ c₀ γ τ n F a) (hc : c₀ ≤ c₁) :
    Paid T K fixed θ c₁ γ τ n F a := by
  obtain ⟨S,hS,hF,ha⟩ := h
  exact ⟨fun i => (S i).weaken hc,hS,hF,ha⟩

theorem Paid.transpose (h : Paid T K fixed θ c₀ γ τ n F a) :
    Paid T K fixed θ c₀ γ τ n (fun j ω => (F j ω)ᵀ) a := by
  obtain ⟨S,hS,hF,ha⟩ := h
  refine ⟨fun i => (S i).transpose,hS,fun j ω hj => ?_,ha⟩
  simp only [hF j ω hj, transpose_sum]
  rfl

theorem Paid.sandwich (h : Paid T K fixed θ c₀ γ τ n F a) {A : Matrix R R' ℝ} (hA : top A ≤ 1)
    {B : Matrix C C' ℝ} (hB : top B ≤ 1) :
    Paid T K fixed θ c₀ γ τ n (fun j ω => Aᵀ * F j ω * B) a := by
  obtain ⟨S,hS,hF,ha⟩ := h
  refine ⟨fun i => (S i).sandwich hA hB,hS,fun j ω hj => ?_,ha⟩
  simp only [hF j ω hj, Matrix.mul_sum, Matrix.sum_mul]
  rfl

theorem Paid.left (h : Paid T K fixed θ c₀ γ τ n F a) {A : Matrix R R' ℝ} (hA : top A ≤ 1) :
    Paid T K fixed θ c₀ γ τ n (fun j ω => Aᵀ * F j ω) a := by
  have h₁ : top (1 : Matrix C C ℝ) ≤ 1 := top_le_of_dot zero_le_one fun x => by
    rw [one_mulVec,one_pow,one_mul]
  simpa only [Matrix.mul_one] using h.sandwich hA h₁

theorem Paid.smul (h : Paid T K fixed θ c₀ γ τ n F a) {z : ℝ} (hz : |z| ≤ 1) :
    Paid T K fixed θ c₀ γ τ n (fun j ω => z • F j ω) a := by
  have h₁ : top (1 : Matrix R R ℝ) ≤ 1 := top_le_of_dot zero_le_one fun x => by
    rw [one_mulVec,one_pow,one_mul]
  have h₂ : top (z • (1 : Matrix R R ℝ)) ≤ 1 := (top_smul_le _ _).trans
    ((mul_le_of_le_one_right (abs_nonneg _) h₁).trans hz)
  simpa only [transpose_smul, transpose_one, Matrix.smul_mul, Matrix.one_mul] using h.left h₂

theorem Paid.neg (h : Paid T K fixed θ c₀ γ τ n F a) :
    Paid T K fixed θ c₀ γ τ n (fun j ω => -F j ω) a := by
  simpa only [neg_one_smul] using h.smul (by norm_num : |(-1:ℝ)| ≤ 1)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Cut
end
