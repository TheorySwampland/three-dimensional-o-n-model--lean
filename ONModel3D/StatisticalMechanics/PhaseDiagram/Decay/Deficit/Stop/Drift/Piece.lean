module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Double
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift.Interpolate

/-! Building the row decomposition one piece at a time. The observed matrix and its
unmarked window gains are built at the same time as the adaptive and fixed clocks.
See positive/insert.md (3), (8). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift

open Matrix Finset Schatten Endpoint
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert
  (Scale NewGain SumGain)

variable {V Ω : Type} [Fintype V] [DecidableEq V] [Fintype Ω]
  {T : Schatten.Tree Ω} {K J ℓ d : ℕ} {Λ : Scale V}
  {N : ℕ → ℕ} {fixed : ∀ M, ℕ → Fin (N M)} {γ E : ℝ} {site : Fin K → V} {m : ℕ}
  {I : Option (Set V)} {U : Ω → Fin K → (Fin d → V) → ℝ} {α α' β β' : Ω → ℝ}
  {X Y : Option (Set V) → Ω → Matrix (Fin K) (Fin d → Slot V K) ℝ}

/-- One component with both its time and its window estimates. -/
structure Piece (T : Schatten.Tree Ω) (fixed : ∀ M, ℕ → Fin (N M)) (γ E : ℝ)
    (Λ : Scale V) (ℓ : ℕ) (I : Option (Set V))
    (X : Option (Set V) → Ω → Matrix (Fin K) (Fin d → Slot V K) ℝ) (α α' : Ω → ℝ) : Prop where
  plain : Cut.Ready T K fixed γ Fin.val (X none) α
  marked : Cut.Ready T K fixed γ Fin.val (X I) α'
  gain : ∀ ω, NewGain (fine K Λ) (rankBase Λ) ℓ 4 (X none ω) (α ω) E
  sum : ∀ ω, SumGain (fine K Λ) (rankBase Λ) ℓ (X none ω) (α ω) (((d:ℝ)+3)/2)

/-- The extra estimates for the two copies of the same coefficient. -/
def TwinPiece (Λ : Scale V) (ℓ : ℕ) (E : ℝ) (I : Option (Set V))
    (X : Option (Set V) → Ω → Matrix (Fin K) (Fin d → Slot V K) ℝ) (α α' : Ω → ℝ) : Prop :=
  (∀ ω, NewGain (fine K Λ) (rankBase Λ) ℓ 4 (X none ω) (α ω) (E + 3*Λ.A/16) ∨
    NewGain (fine K Λ) (rankBase Λ) ℓ 2 (X none ω) (α ω) (4*E)) ∧
  ∀ ω, NewGain (fine K Λ) (rankBase Λ) ℓ 4 (X I ω) (α' ω) (E + 3*Λ.A/16) ∨
    norm 2 (X I ω) ≤ α' ω

/-- One piece with its full gains on the observation matrix. -/
structure Control (T : Schatten.Tree Ω) (fixed : ∀ M, ℕ → Fin (N M)) (γ E : ℝ)
    (site : Fin K → V) (m : ℕ) (Λ : Scale V) (ℓ : ℕ) (I : Option (Set V))
    (U : Ω → Fin K → (Fin d → V) → ℝ) (α α' : Ω → ℝ) (ι : Type) [Fintype ι] where
  parts : Parts T fixed γ E site m Λ ℓ I U α α' ι
  sum : ∀ ω, SumGain (fine K Λ) (rankBase Λ) ℓ (sheet site m none (U ω)) (α ω) (((d:ℝ)+3)/2)

def Piece.join (hX : Piece T fixed γ E Λ ℓ I X α α') (hY : Piece T fixed γ E Λ ℓ I Y β β')
    (h : ∀ I ω, sheet site m I (U ω) = X I ω + Y I ω) :
    Control T fixed γ E site m Λ ℓ I U (fun ω => α ω + β ω) (fun ω => α' ω + β' ω) Bool where
  parts := {
    row := fun t i => if i then X (tag I t) else Y (tag I t)
    cost := fun t i => if i then (if t then α' else α) else (if t then β' else β)
    split := fun t ω => by simp [h]
    ready := fun t i => by
      cases t <;> cases i
      · exact hY.plain
      · exact hX.plain
      · exact hY.marked
      · exact hX.marked
    gain := fun i => by
      cases i
      · exact hY.gain
      · exact hX.gain
    total := fun t ω => by cases t <;> simp }
  sum ω := by rw [h]; exact (hX.sum ω).add (hY.sum ω)

theorem Piece.join_twin (hX : Piece T fixed γ E Λ ℓ I X α α') (hY : Piece T fixed γ E Λ ℓ I Y β β')
    (h : ∀ I ω, sheet site m I (U ω) = X I ω + Y I ω) (hx : TwinPiece Λ ℓ E I X α α')
    (hy : TwinPiece Λ ℓ E I Y β β') : (hX.join hY h).parts.Twin := by
  constructor
  · rintro (_ | _)
    · exact hy.1
    · exact hx.1
  · rintro (_ | _)
    · exact hy.2
    · exact hx.2

def Piece.alone (h : Piece T fixed γ E Λ ℓ I (fun I ω => sheet site m I (U ω)) α α') :
    Control T fixed γ E site m Λ ℓ I U α α' Unit where
  parts := {
    row := fun t _ ω => sheet site m (tag I t) (U ω)
    cost := fun t _ => if t then α' else α
    split := fun _ _ => by simp
    ready := fun t _ => by cases t
                           · exact h.plain
                           · exact h.marked
    gain := fun _ => h.gain
    total := fun t _ => by cases t <;> simp }
  sum := h.sum

theorem Piece.alone_twin (h : Piece T fixed γ E Λ ℓ I (fun I ω => sheet site m I (U ω)) α α')
    (hp : TwinPiece Λ ℓ E I (fun I ω => sheet site m I (U ω)) α α') :
    h.alone.parts.Twin := ⟨fun _ => hp.1,fun _ => hp.2⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift
end
