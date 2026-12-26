module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Prism.Table

/-! Take the pressure constant and the two volume limits simultaneously for all pairs of planes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Prism

open Filter MeasureTheory LeeYang PhaseDiagram
open LayerBridge.Capacity (exchange)
open Large (prismMap action side target uniform torusGain)
open Moderate (planar)
open Moderate.Coupling (Distinct)
open Outer (Table weak strong fourth)
open Five.Path (gap radial)

variable {N : ℕ+} {a b c d : Fin N} {β t q : ℝ}


theorem enlarge {C C' : ℝ} (hβ : 0 < β) (h : Distinct a b c d)
    {n M : ℕ} [NeZero n] [NeZero M] (ht : 0 < t) (hC : C ≤ C')
    (hp : (pair hβ h t n M).Test C t) : (pair hβ h t n M).Test C' t := by
  have := Outer.weak_pos ht
  have := Outer.strong_pos ht
  have := Outer.fourth_pos ht
  exact ⟨hp.pos.trans_le hC,hp.first.trans (by gcongr),hp.next.trans (by gcongr),
    hp.last.trans (by gcongr)⟩

abbrev Quad (N : ℕ+) :=
  {p : Fin N × Fin N × Fin N × Fin N // Distinct p.1 p.2.1 p.2.2.1 p.2.2.2}

theorem uniform_test (hN : 10 ≤ N.val) (hβ : 0 < β) (hz : spontaneousMagnetization N β = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
      ∀ᶠ j in atTop, ∀ᶠ m in atTop,
        ∀ a b c d : Fin N, ∀ h : Distinct a b c d, (pair hβ h t (side m) (side j)).Test C t := by
  classical
  have he (p : Quad N) := test hβ p.2 hN hz
  choose C hC hT using he
  obtain ⟨A,hA⟩ := (Set.finite_range C).bddAbove
  refine ⟨max 1 A,zero_lt_one.trans_le (le_max_left _ _),fun t ht ht₁ => ?_⟩
  filter_upwards [Filter.eventually_all.mpr fun p => hT p t ht ht₁] with j hj
  filter_upwards [Filter.eventually_all.mpr hj] with m hm a b c d h
  exact enlarge hβ h ht ((hA (Set.mem_range_self (⟨(a,b,c,d),h⟩ : Quad N))).trans
    (le_max_right _ _)) (hm ⟨(a,b,c,d),h⟩)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Prism
end
