module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Cut.Twin
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert.Density
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Paid
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Variation

/-! The low observation matrices that can be used in either kind of drift. Each has a
deterministic division estimate or a square norm bound. See positive/insert.md (8), (9). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Cut

open Matrix Finset Schatten
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert

variable {Ω O D : Type} [Fintype Ω] [Fintype O] [Fintype D] [DecidableEq D]
  {T : Schatten.Tree Ω} {K : ℕ} {G : ℕ → ℕ} {fixed : ∀ M, ℕ → Fin (G M)}
  {θ c₀ γ : ℝ} {time : O → ℕ} {X : Ω → Matrix O D ℝ}

omit [Fintype O] [Fintype D] [DecidableEq D] in
theorem Adapted.read (h : Adapted T K time X) (o : O) (ho : time o < K) :
    T.Known (time o) fun ω => X ω o := by
  intro ω ω' hs
  have h₁ := congrArg (fun A => A o) (h _ ho ω ω' hs)
  exact funext fun a => by simpa [within] using congrFun h₁ a

/-- Fixed division bound for the fourth sums of a low table. -/
def Static (K : ℕ) (fixed : ∀ M, ℕ → Fin (G M)) (γ : ℝ) (time : O → ℕ)
    (X : Ω → Matrix O D ℝ) (α : Ω → ℝ) : Prop :=
  ∀ ω M, 0 < M → ∑ t, norm 4 (within time (part K (fixed M) t) (X ω)) ^ 4 ≤
    (α ω * (M:ℝ)^(-(γ/2))) ^ 4

/-- Either kind of low matrix. -/
structure Ready (T : Schatten.Tree Ω) (K : ℕ) (fixed : ∀ M, ℕ → Fin (G M)) (γ : ℝ)
    (time : O → ℕ) (X : Ω → Matrix O D ℝ) (α : Ω → ℝ) : Prop where
  adapted : Adapted T K time X
  bounded : ∀ ω, norm 4 (X ω) ≤ α ω
  split : (∀ ω, norm 2 (X ω) ≤ α ω) ∨ Static K fixed γ time X α

theorem Ready.nonneg {α : Ω → ℝ} (h : Ready T K fixed γ time X α) (ω : Ω) : 0 ≤ α ω :=
  (norm_nonneg _ _).trans (h.bounded ω)

theorem Ready.of_two {α : Ω → ℝ} (h : Adapted T K time X) (hα : ∀ ω, norm 2 (X ω) ≤ α ω) :
    Ready T K fixed γ time X α :=
  ⟨h,fun ω => (norm_four_le_two _).trans (hα ω),.inl hα⟩

variable {V C : Type} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
  {b b' n : ℕ} {Y : Ω → Matrix O (Fin b → V) ℝ} {Z : Ω → Matrix O (Fin b' → V) ℝ}
  {W : Ω → O → Matrix (Old V n) C ℝ}

omit [DecidableEq V] in
theorem adapted_density (hY : Adapted T K time Y) (hZ : Adapted T K time Z)
    (hW : ∀ o, time o < K → T.Known (time o) fun ω => W ω o) {j : ℕ} (hj : j < K) :
    T.Known j fun ω => density time (Y ω) (Z ω) (W ω) j := by
  intro ω ω' hs
  refine sum_congr rfl fun o ho => ?_
  have ho' : time o = j := (mem_filter.mp ho).2
  have h₁ := ho'.trans_lt hj
  have h₂ := T.anti ho'.le hs
  have h₃ : Y ω o = Y ω' o := hY.read o h₁ ω ω' h₂
  have h₄ : Z ω o = Z ω' o := hZ.read o h₁ ω ω' h₂
  have h₅ : W ω o = W ω' o := hW o h₁ ω ω' h₂
  rw [mass,mass,h₃,h₄,h₅]

/-- Bounds for a pair of low factors with a path-dependent upper bound on the old matrix.
The additional block estimates are used only on the fine part of the cost. -/
structure Window (Λ : Scale V) (r₀ m : ℕ) (Y : Matrix O (Fin b → V) ℝ)
    (Z : Matrix O (Fin b' → V) ℝ) (W : O → Matrix (Old V n) C ℝ) (α β B₀ E : ℝ) : Prop where
  nonneg : 0 ≤ B₀
  bounded : ∀ o, norm 4 (W o) ≤ B₀
  level : Level fun o => W o
  gain : ∃ B : ∀ i, Fin 2 → Fin (Λ.T / width Λ (r₀*2^i) + 4) → ℝ,
    (∀ i < m, ∀ s o t, norm 4 (rowPart (oldLabel Λ (width Λ (r₀*2^i)) s) t (W o)) ≤ B i s t) ∧
    (∀ i < m, ∀ s a δ, pairSum Λ (width Λ (r₀*2^i)) Y a δ (B i s) ≤
      α * B₀ * decay r₀ i E) ∧
    (∀ i < m, ∀ s a δ, pairSum Λ (width Λ (r₀*2^i)) Z a δ (B i s) ≤
      β * B₀ * decay r₀ i E)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Cut
end
