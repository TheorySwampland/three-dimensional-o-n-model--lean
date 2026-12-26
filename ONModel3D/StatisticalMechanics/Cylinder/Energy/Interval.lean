module

public import ONModel3D.StatisticalMechanics.Cylinder.Energy.Finite
import Mathlib.Tactic.Linarith

/-! The low interval and the first singlet interval may be taken
simultaneously, with all four endpoints away from the model spectrum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Energy

open Filter Real
open scoped Topology

theorem intervals :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε < π ∧
      -ε ∉ Set.range frequency ∧ 4*π - ε/2 ∉ Set.range frequency ∧
      4*π - ε ∉ Set.range frequency ∧ 4*π + ε ∉ Set.range frequency ∧
      ∀ a, frequency a ∈ Set.Ioo (4*π - ε) (4*π + ε) ↔ frequency a = 4*π := by
  obtain ⟨d,hd,he⟩ := isolated (4*π)
  filter_upwards [Ioo_mem_nhdsGT (lt_min pi_pos hd)] with ε hε
  obtain ⟨hε,hπ,hδ⟩ := And.intro hε.1 (lt_min_iff.mp hε.2)
  have hx (a) (h : |frequency a - 4*π| ≤ ε) : frequency a = 4*π := by
    by_contra hn
    exact hδ.not_ge ((he a hn).trans h)
  have hh (x : ℝ) (h : |x - 4*π| ≤ ε) (hne : x ≠ 4*π) : x ∉ Set.range frequency := by
    rintro ⟨a,rfl⟩
    exact hne (hx a h)
  refine ⟨hε,hπ,?_,hh _ ?_ ?_,hh _ ?_ ?_,hh _ ?_ ?_,?_⟩
  · rintro ⟨a,ha⟩
    linarith only [ha,hε,frequency_nonneg a]
  · rw [abs_le]; constructor <;> linarith
  · linarith
  · rw [abs_le]; constructor <;> linarith
  · linarith
  · rw [abs_le]; constructor <;> linarith
  · linarith
  intro a
  constructor
  · rintro ⟨h₁,h₂⟩
    exact hx a (abs_le.mpr ⟨by linarith,by linarith⟩)
  intro ha
  exact ⟨by linarith,by linarith⟩

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Energy
end
