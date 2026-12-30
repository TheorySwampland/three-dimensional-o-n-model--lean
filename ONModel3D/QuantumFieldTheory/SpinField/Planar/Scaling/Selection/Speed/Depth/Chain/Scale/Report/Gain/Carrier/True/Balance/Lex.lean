module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Cross
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Bill
import Mathlib.Algebra.Order.Group.PiLex

/-! The deterministic lexicographic disclosure is a schedule. Its
exchanges can therefore be compared to any stationary reading order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset Tier
open scoped Classical

namespace Schedule

def lexBefore (V : Finset Site) (v : Site) := V.filter fun i => i ∈ earlier v

theorem lex_inter {W V : Finset Site} (h : W ⊆ V) (v : Site) :
    lexBefore V v ∩ W = lexBefore W v := by
  ext i
  simp only [lexBefore,mem_inter,mem_filter]
  exact ⟨fun he => ⟨he.2,he.1.2⟩,fun he => ⟨⟨h he.1,he.2⟩,he.1⟩⟩

theorem lex_shift (V : Finset Site) (v z : Site) :
    lexBefore (V.map (Equiv.addLeft z).toEmbedding) (z+v) =
      (lexBefore V v).map (Equiv.addLeft z).toEmbedding := by
  rw [lexBefore,filter_map,lexBefore]
  refine congrArg (Finset.map _) (filter_congr fun i _ => ?_)
  change toLex z + toLex i < toLex z + toLex v ↔ toLex i < toLex v
  exact add_lt_add_iff_left _

theorem lex_sum (V : Finset Site) (H : Finset Site → ℝ) :
    ∑ v ∈ V, (H (lexBefore V v) - H (insert v (lexBefore V v))) = H ∅ - H V := by
  let L := fun S : Set Site => H (V.filter fun i => i ∈ S)
  have he {S T : Set Site} (h : ∀ i ∈ V, i ∈ S ↔ i ∈ T) : L S = L T :=
    congrArg H (filter_congr h)
  have h₀ : L ∅ = H ∅ := by simp [L]
  have h₁ : L V = H V := by
    unfold L
    refine congrArg H (ext fun i => ?_)
    simp only [mem_filter,mem_coe,and_self]
  rw [← h₀,← h₁,scan V L he]
  refine sum_congr rfl fun v hv => congrArg (H (lexBefore V v) - ·) (congrArg H ?_)
  ext i
  simp only [mem_insert,lexBefore,mem_filter,Set.mem_insert_iff]
  rcases eq_or_ne i v with hi | hi
  · subst i
    simp [hv]
  simp [hi]

/-- Lexicographic order on all sites, restricted to the current region. -/
def lex : Schedule where
  mean V v := LinearMap.proj (lexBefore V v)
  unit _ := rfl
  positive := by
    intro V v f _ h
    exact h (lexBefore V v) (filter_subset _ _) fun hv => lt_irrefl (toLex v) (mem_filter.mp hv).2
  restrict _ h f := congrArg f (lex_inter h _)
  translate _ z f := congrArg f (lex_shift _ _ z)
  telescope := lex_sum

theorem lex_change (V : Finset Site) (v : Site) (H : Finset Site → ℝ) :
    lex.change V v H = H (lexBefore V v) - H (insert v (lexBefore V v)) := rfl

end Schedule

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
