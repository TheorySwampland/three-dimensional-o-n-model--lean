module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Cut.Term
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert.CutTwin
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith

/-! The drift terms of the observation equations as terms with segments: the contraction of a
low table with a noise matrix, and the product of two low tables with the current tables. One low
table is square summable, or has small fourth sums over the fixed division. See positive/insert.md
(8), (9). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Cut

open Matrix Finset Schatten
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert

section Build

variable {Ω : Type} [Fintype Ω] {T : Schatten.Tree Ω} {K : ℕ} {R C O D O' D' : Type} [Fintype R]
  [Fintype C] [DecidableEq R] [DecidableEq C] [Fintype O] [Fintype D] [DecidableEq D] [Fintype O']
  [Fintype D'] [DecidableEq D'] {G : ℕ → ℕ} {fixed : ∀ M, ℕ → Fin (G M)} {θ c₀ γ : ℝ}

/-- The rows up to a time are known at this time. -/
def Adapted {D : Type} (T : Schatten.Tree Ω) (K : ℕ) (time : O → ℕ) (X : Ω → Matrix O D ℝ) : Prop :=
  ∀ j < K, T.Known j fun ω => within time (range (j+1)) (X ω)

omit [Fintype O] in
theorem Adapted.before {D : Type} {time : O → ℕ} {X : Ω → Matrix O D ℝ} (h : Adapted T K time X)
    {j : ℕ} (hj : j < K) : T.Known j fun ω => within time (range j) (X ω) := by
  have h1 := (h j hj).comp fun Z => within time (range j) Z
  have h2 : (fun ω => within time (range j) (within time (range (j+1)) (X ω))) =
      fun ω => within time (range j) (X ω) := funext fun ω => by
    refine Matrix.ext fun o x => ?_
    simp only [within, of_apply, mem_range]
    split_ifs <;> first | rfl | omega
  exact h2 ▸ h1

/-- A term with a square summable factor. -/
def adaptedTerm {time : O → ℕ} {time' : O' → ℕ} {X : Ω → Matrix O D ℝ} {Y : Ω → Matrix O' D' ℝ}
    (hX : Adapted T K time X) (hY : Adapted T K time' Y) (hγ : γ ≤ 1/3) (F : ℕ → Ω → Matrix R C ℝ)
    (full : Ω → ℝ) (hfull : ∀ ω, norm 2 (X ω) * norm 4 (Y ω) ≤ full ω)
    (h : ∀ ω J, (∀ j ∈ J, j < K) → Row.Splits K (fun j => F j ω) (· ∈ J)
      (c₀ * ((norm 4 (within time J (X ω)) * norm 4 (within time' J (Y ω))) ^ (1-θ) * full ω ^ θ))) :
    Term T K R C fixed θ c₀ γ where
  drift := F
  clock j ω := clock time time' (X ω) (Y ω) j
  size ω J := norm 4 (within time J (X ω)) * norm 4 (within time' J (Y ω))
  full := full
  known j hj ω ω' hs := by
    have h1 : within time (range (j+1)) (X ω) = within time (range (j+1)) (X ω') := hX j hj ω ω' hs
    have h2 : within time' (range (j+1)) (Y ω) = within time' (range (j+1)) (Y ω') := hY j hj ω ω' hs
    have h3 : within time (range j) (X ω) = within time (range j) (X ω') := hX.before hj ω ω' hs
    have h4 : within time' (range j) (Y ω) = within time' (range j) (Y ω') := hY.before hj ω ω' hs
    simp only [clock, product, h1, h2, h3, h4]
  clock_nonneg j ω := clock_nonneg time time' (X ω) (Y ω) j
  size_nonneg ω J := mul_nonneg (norm_nonneg 4 _) (norm_nonneg 4 _)
  full_nonneg ω := (mul_nonneg (norm_nonneg 2 _) (norm_nonneg 4 _)).trans (hfull ω)
  splits := h
  small {M} hM {d} hd ω hω {q} f hf := by
    refine (adapted_small hM hd ((hfull ω).trans hω) fun i e _ _ he => (hf i e he).1).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg d)
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hM) (by linarith)

/-- A term with a factor of small fourth sums over the fixed division. -/
def fixedTerm {time : O → ℕ} {time' : O' → ℕ} {X : Ω → Matrix O D ℝ} {Y : Ω → Matrix O' D' ℝ}
    {a : Ω → ℝ} (ha : ∀ ω, 0 ≤ a ω) (hX : ∀ ω M, 0 < M → ∑ t, norm 4 (within time
      (part K (fixed M) t) (X ω)) ^ 4 ≤ (a ω * (M:ℝ)^(-(γ/2))) ^ 4)
    (F : ℕ → Ω → Matrix R C ℝ) (full : Ω → ℝ) (hfull : ∀ ω, a ω * norm 4 (Y ω) ≤ full ω)
    (h : ∀ ω J, (∀ j ∈ J, j < K) → Row.Splits K (fun j => F j ω) (· ∈ J)
      (c₀ * ((norm 4 (within time J (X ω)) * norm 4 (within time' J (Y ω))) ^ (1-θ) * full ω ^ θ))) :
    Term T K R C fixed θ c₀ γ where
  drift := F
  clock _ _ := 0
  size ω J := norm 4 (within time J (X ω)) * norm 4 (within time' J (Y ω))
  full := full
  known _ _ _ _ _ := rfl
  clock_nonneg _ _ := le_rfl
  size_nonneg ω J := mul_nonneg (norm_nonneg 4 _) (norm_nonneg 4 _)
  full_nonneg ω := (mul_nonneg (ha ω) (norm_nonneg 4 _)).trans (hfull ω)
  splits := h
  small {M} hM {d} hd ω hω {q} f hf := by
    have hM' : (0:ℝ) < M := by exact_mod_cast hM
    refine (fixed_small (fun i e he => (hf i e he).2) (hX ω M hM)).trans ?_
    have h1 : ((M:ℝ)^(-(γ/2)))^2 = (M:ℝ)^(-γ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hM'.le]; congr 1; push_cast; ring
    have h2 := pow_le_pow_left₀ (mul_nonneg (ha ω) (norm_nonneg 4 (Y ω))) ((hfull ω).trans hω) 2
    calc _ = (a ω * norm 4 (Y ω))^2 * ((M:ℝ)^(-(γ/2)))^2 := by ring
      _ ≤ d^2 * ((M:ℝ)^(-(γ/2)))^2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
      _ = _ := by rw [h1]

end Build

variable {b b' : ℕ}

/-- The contraction of a low table with a noise matrix is a term. The low table is square summable
or has small fourth sums over the fixed division. -/
theorem drift_term_on {A : ℝ} (hA : 1 ≤ A) (b : ℕ) [NeZero b] : ∃ D, 0 < D ∧
    ∀ {Ω V O C : Type} [Fintype Ω] [Fintype V] [DecidableEq V] [Fintype O] [DecidableEq O] [Fintype C]
      [DecidableEq C] {T : Schatten.Tree Ω} {K : ℕ} {Λ : Scale V} {n r₀ m : ℕ} {G : ℕ → ℕ}
      {fixed : ∀ M, ℕ → Fin (G M)} {θ E γ : ℝ}, Λ.A = A → Ranks Λ b n r₀ m → 0 ≤ θ → θ ≤ 1 →
      ((b:ℝ)+3)/2 ≤ θ * E → γ ≤ 1/3 → ∀ (P : ∀ k, Pick b k → Prop) [∀ k, DecidablePred (P k)]
        (time : O → ℕ) {X : Ω → Matrix O (Fin b → V) ℝ} {H : Ω → Matrix (O × Old V n) C ℝ}
        {α η : Ω → ℝ}, Adapted T K time X → Adapted T K (fun p : O × Old V n => time p.1) H →
        (∀ ω, norm 4 (X ω) ≤ α ω) → (∀ ω, norm 4 (H ω) ≤ η ω) →
        (∀ ω, Level fun o y c => H ω (o,y) c) →
        (∀ ω, NewGain Λ r₀ m 4 (X ω) (α ω) E ∨ FlowOn Λ r₀ m (H ω) (η ω) (2*E)) →
        ((∀ ω, norm 2 (X ω) ≤ α ω) ∨ ∀ ω M, 0 < M → ∑ t, norm 4 (within time
          (part K (fixed M) t) (X ω)) ^ 4 ≤ (α ω * (M:ℝ)^(-(γ/2))) ^ 4) →
        ∃ S : Term T K (Full V b n) C fixed θ (D * ((Λ.v^b)⁻¹ * √((r₀:ℝ)^b))) γ,
          (∀ ω, S.size ω (range K) ≤ S.full ω) ∧
          (∀ j ω, S.drift j ω = Matrix.of fun z i => insertion Λ P (driftStep time (X ω) (H ω) j) z i) ∧
            ∀ ω, S.full ω = α ω * η ω := by
  obtain ⟨D,hD,h⟩ := drift_segment_on hA b
  refine ⟨D,hD,fun {Ω V O C} _ _ _ _ _ _ _ {T K Λ n r₀ m G fixed θ E γ} hΛ hr hθ hθ1 hE hγ P _ time
    {X H α η} hX hH hα hη hs hg hx => ?_⟩
  have h1 (ω : Ω) (J : Finset ℕ) (hJ : ∀ j ∈ J, j < K) := by
    have h2 := h hΛ hr P time (hα ω) (hη ω) (hs ω) hθ hθ1 hE (hg ω) J hJ
    rw [← mul_assoc D] at h2
    exact h2
  have hα0 (ω : Ω) := (norm_nonneg 4 (X ω)).trans (hα ω)
  have h2 (ω : Ω) : norm 4 (within time (range K) (X ω)) *
      norm 4 (within (fun p : O × Old V n => time p.1) (range K) (H ω)) ≤ α ω * η ω :=
    mul_le_mul ((norm_within_le _ _ _).trans (hα ω)) ((norm_within_le _ _ _).trans (hη ω))
      (norm_nonneg _ _) (hα0 ω)
  rcases hx with hx | hx
  · exact ⟨adaptedTerm hX hH hγ (fun j ω => Matrix.of fun z i =>
      insertion Λ P (driftStep time (X ω) (H ω) j) z i) (fun ω => α ω * η ω)
        (fun ω => mul_le_mul (hx ω) (hη ω) (norm_nonneg 4 _) (hα0 ω)) h1,h2,fun _ _ => rfl,fun _ => rfl⟩
  · exact ⟨fixedTerm hα0 hx (fun j ω => Matrix.of fun z i =>
      insertion Λ P (driftStep time (X ω) (H ω) j) z i) (fun ω => α ω * η ω)
        (fun ω => mul_le_mul_of_nonneg_left (hη ω) (hα0 ω)) h1,h2,fun _ _ => rfl,fun _ => rfl⟩


/-- The contraction of a low table with a noise matrix is a term. The low table is square summable
or has small fourth sums over the fixed division. -/
theorem drift_term_whole {A : ℝ} (hA : 1 ≤ A) (b : ℕ) [NeZero b] : ∃ D, 0 < D ∧
    ∀ {Ω V O C : Type} [Fintype Ω] [Fintype V] [DecidableEq V] [Fintype O] [DecidableEq O] [Fintype C]
      [DecidableEq C] {T : Schatten.Tree Ω} {K : ℕ} {Λ : Scale V} {n r₀ m : ℕ} {G : ℕ → ℕ}
      {fixed : ∀ M, ℕ → Fin (G M)} {θ E γ : ℝ}, Λ.A = A → Ranks Λ b n r₀ m → 0 ≤ θ → θ ≤ 1 →
      ((b:ℝ)+3)/2 ≤ θ * E → γ ≤ 1/3 → ∀ (P : ∀ k, Pick b k → Prop) [∀ k, DecidablePred (P k)]
        (time : O → ℕ) {X : Ω → Matrix O (Fin b → V) ℝ} {H : Ω → Matrix (O × Old V n) C ℝ}
        {α η : Ω → ℝ}, Adapted T K time X → Adapted T K (fun p : O × Old V n => time p.1) H →
        (∀ ω, norm 4 (X ω) ≤ α ω) → (∀ ω, norm 4 (H ω) ≤ η ω) →
        (∀ ω, Level fun o y c => H ω (o,y) c) →
        (∀ ω, NewGain Λ r₀ m 4 (X ω) (α ω) E ∨ FlowGain Λ r₀ m (H ω) (η ω) (2*E)) →
        ((∀ ω, norm 2 (X ω) ≤ α ω) ∨ ∀ ω M, 0 < M → ∑ t, norm 4 (within time
          (part K (fixed M) t) (X ω)) ^ 4 ≤ (α ω * (M:ℝ)^(-(γ/2))) ^ 4) →
        ∃ S : Term T K (Full V b n) C fixed θ (D * ((Λ.v^b)⁻¹ * √((r₀:ℝ)^b))) γ,
          (∀ ω, S.size ω (range K) ≤ S.full ω) ∧
          (∀ j ω, S.drift j ω = Matrix.of fun z i => insertion Λ P (driftStep time (X ω) (H ω) j) z i) ∧
            ∀ ω, S.full ω = α ω * η ω := by
  obtain ⟨D,hD,h⟩ := drift_term_on hA b
  refine ⟨D,hD,fun {Ω V O C} _ _ _ _ _ _ _ {T K Λ n r₀ m G fixed θ E γ} hΛ hr hθ hθ1 hE hγ P _ time
    {X H α η} hX hH hα hη hs hg hx => h hΛ hr hθ hθ1 hE hγ P time hX hH hα hη hs ?_ hx⟩
  exact fun ω => (hg ω).imp_right fun h₁ => ⟨h₁.1,fun i hi s t _ => h₁.2 i hi s t⟩

/-- The contraction of a low table with a noise matrix is a term. The low table is square summable
or has small fourth sums over the fixed division. -/
theorem drift_term {A : ℝ} (hA : 1 ≤ A) (b : ℕ) [NeZero b] : ∃ D, 0 < D ∧
    ∀ {Ω V O C : Type} [Fintype Ω] [Fintype V] [DecidableEq V] [Fintype O] [DecidableEq O] [Fintype C]
      [DecidableEq C] {T : Schatten.Tree Ω} {K : ℕ} {Λ : Scale V} {n r₀ m : ℕ} {G : ℕ → ℕ}
      {fixed : ∀ M, ℕ → Fin (G M)} {θ E γ : ℝ}, Λ.A = A → Ranks Λ b n r₀ m → 0 ≤ θ → θ ≤ 1 →
      ((b:ℝ)+3)/2 ≤ θ * E → γ ≤ 1/3 → ∀ (P : ∀ k, Pick b k → Prop) [∀ k, DecidablePred (P k)]
        (time : O → ℕ) {X : Ω → Matrix O (Fin b → V) ℝ} {H : Ω → Matrix (O × Old V n) C ℝ}
        {α η : Ω → ℝ}, Adapted T K time X → Adapted T K (fun p : O × Old V n => time p.1) H →
        (∀ ω, norm 4 (X ω) ≤ α ω) → (∀ ω, norm 4 (H ω) ≤ η ω) →
        (∀ ω, Level fun o y c => H ω (o,y) c) →
        (∀ ω, NewGain Λ r₀ m 4 (X ω) (α ω) E ∨ FlowGain Λ r₀ m (H ω) (η ω) (2*E)) →
        ((∀ ω, norm 2 (X ω) ≤ α ω) ∨ ∀ ω M, 0 < M → ∑ t, norm 4 (within time
          (part K (fixed M) t) (X ω)) ^ 4 ≤ (α ω * (M:ℝ)^(-(γ/2))) ^ 4) →
        ∃ S : Term T K (Full V b n) C fixed θ (D * ((Λ.v^b)⁻¹ * √((r₀:ℝ)^b))) γ,
          (∀ j ω, S.drift j ω = Matrix.of fun z i => insertion Λ P (driftStep time (X ω) (H ω) j) z i) ∧
            ∀ ω, S.full ω = α ω * η ω := by
  obtain ⟨D,hD,h⟩ := drift_term_whole hA b
  refine ⟨D,hD,fun {Ω V O C} _ _ _ _ _ _ _ {T K Λ n r₀ m G fixed θ E γ} hΛ hr hθ hθ1 hE hγ P _ time
    {X H α η} hX hH hα hη hs hg hx => ?_⟩
  obtain ⟨S,_,h₁,h₂⟩ := h hΛ hr hθ hθ1 hE hγ P time hX hH hα hη hs hg hx
  exact ⟨S,h₁,h₂⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Cut
end
