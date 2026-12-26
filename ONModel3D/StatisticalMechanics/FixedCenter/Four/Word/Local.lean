module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Good
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Outside.Result

/-! The local one-word comparison including the complement of the cutoff,
oneaxis/branch.md (6). No truncation of arrow counts is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word

open PhaseDiagram MeasureTheory Four.Stream
open scoped ENNReal

variable {N : ℕ+} {V E J : Type} {s L : ℝ} {G : Graph N V E}
  {p : Profile N V E} {X : Finset V} {Y : Finset E} {i : V} {k m : ℕ}
  {q : XY.Charge (Table V E)} {ξ : J → XY.Charge (Table V E)} {b : J → ℝ}

variable [Fintype V] [Fintype E] [Fintype J] [DecidableEq V] [DecidableEq E]
  (h : Lift G X Y i k q m) (hs : 0 < s) (hs' : s ≤ 1) (hL : 4 ≤ L)
  (ξ : J → XY.Charge (Table V E)) (hb : ∀ j, 0 ≤ b j)
include h hs hs' hL hb

theorem Lift.bound {K : ℝ} (hβ : 8 * G.β ≤ L) (hK : 0 ≤ K)
    (hst : Outside.Stable Y K (tilt G s ξ b)) :
    (∫ x, inserted G s ξ b q x ∂G.snap s) ≤
      expense G L X Y k m *
        (∫ x, Harmonic.endpoint G.a G.b G.c G.d k (x.1.1 i) * tilt G s ξ b x ∂G.snap s) +
      12 * K * Y.card * Real.exp (-(Outside.decay G.β) * L ^ 2) *
        ∫ x, tilt G s ξ b x ∂G.snap s := by
  have h₁ := integrable_inserted G s ξ b q
  have h₂ := integrable_tilt G s ξ b
  have h₃ := Outside.bound G hs hs' hβ hK (measurable_tilt G s ξ b)
    h₂ (fun x => (tilt_pos G s ξ b x).le) hst
  rw [← integral_add_compl (measurableSet_good_record G s L Y) h₁]
  refine add_le_add (h.good hs hs' hL ξ hb) ?_
  exact (integral_mono h₁.restrict h₂.restrict
    fun x => (le_abs_self _).trans (inserted_abs G s ξ b q x)).trans h₃

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word
end
