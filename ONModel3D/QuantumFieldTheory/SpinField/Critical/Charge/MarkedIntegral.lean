module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.MarkedEdge

/-! The four possible single-occurrence symbols of each open endpoint
are obtained by complementing the two unused pins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Multi

open MeasureTheory

namespace Term

variable {V κ : Type} (G : κ → Term V) (i j : V)

theorem extend_origin (hn : ∀ k, (G k).Neutral) :
    assign (extend G i j) originValue = 0 := by
  funext p
  rcases p with p|(_|k)
  · rfl
  · rfl
  · exact (hn k).origin

variable [DecidableEq κ]

def markedSymbol (S : Finset (Port (Option κ))) (u v : Rotor) : ℂ :=
  symbol (x none ∈ S) (y none ∉ S) u * symbol (X none ∈ S) (Y none ∉ S) v

variable [Fintype κ]

theorem read_marked (S : Finset (Port (Option κ))) (ω : V → Rotor) :
    (diagram (extend G i j)).localRead Prod.fst none (ports none \ S) ω =
      markedSymbol S (ω i) (ω j) := by
  rw [read_two _ none rfl]
  simp [markedSymbol,ports,extend,vertex]

def approximant (s : ℝ) (ω : V → Rotor) := ∏ k, (1 + (s : ℂ) * reading 0 ω (G k))

theorem marked_product (hn : ∀ k, (G k).Neutral) (s : ℝ)
    (S : Finset (Port (Option κ))) (ω : V → Rotor) :
    (∏ k, factor ((diagram (extend G i j)).wires \ (layout (extend G i j)).mask none)
      ((layout (extend G i j)).mask k) (openFactor G s k) 0
      ((layout (extend G i j)).markedRead none S k) ω) =
      markedSymbol S (ω i) (ω j) * approximant G s ω := by
  rw [Fintype.prod_option,openFactor,(layout _).marked_self]
  refine congrArg₂ (· * ·) (read_marked _ _ _ _ _) ?_
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [(layout _).marked_factor none S (show some k ≠ none by simp)]
  have ht := localValue_eq (extend G i j) (some k) s 0 ω
  rw [localValue,extend_origin G i j hn,zero_smul,add_zero] at ht
  exact ht

variable [DecidableEq V] [Fintype V]

theorem integral_markedSymbol (w : V → Profile) (hn : ∀ k, (G k).Neutral) (s : ℝ)
    {S : Finset (Port (Option κ))} (hs : S ⊆ {x none,y none,X none,Y none}) :
    (∫ ω, markedSymbol S (ω i) (ω j) * approximant G s ω ∂productLaw w) =
      (twoSite G i j w s (S.map flipEmbedding) : ℂ) := by
  have he := (layout (extend G i j)).integral_marked none S w (openFactor G s)
    (by rw [open_mask]; exact hs)
  simp_rw [marked_product G i j hn] at he
  exact he

end Term

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Multi
end
