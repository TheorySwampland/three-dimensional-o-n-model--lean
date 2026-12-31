module

public import ONModel3D.StatisticalMechanics.Cylinder.Depletion.Local.Field
public import ONModel3D.StatisticalMechanics.Cylinder.Depletion.Local.Step
import ONModel3D.StatisticalMechanics.GibbsLimit
import Mathlib.Tactic.Positivity

/-! The field-law local estimate of ordered/depletion.md, section III.
It holds for each spin coordinate and all translations of every
quotient on which the surrounding window embeds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Depletion.Local

open PhaseDiagram Stiffness Stem

open Filter

theorem result (N : ℕ+) (hN : 2 ≤ N.val) {β : ℝ} (hβ : 0 < β)
    (hm : 0 < spontaneousMagnetization N β) (b : Fin N) : Localized N β b := by
  intro δ τ K hδ hτ _
  obtain ⟨ν,hν⟩ := exists_gibbs N β
  have hb : ‖(ExternalField.unit b).val‖ = 1 := norm_eq_of_mem_sphere _
  obtain ⟨d,C,hd,hC,h⟩ := choose_step hN hβ hm hν hb hδ
  have hlong : ∀ᶠ m in atTop, ∀ k : Fin 3, AtField β τ K (δ*d) b d k m :=
    eventually_all.mpr fun k => field_estimate hβ hν hτ K (by positivity) (h k).1
  have hshort : ∀ᶠ m in atTop, ∀ k : Fin 3, AtField β τ K C b 1 k m :=
    eventually_all.mpr fun k => field_estimate hβ hν hτ K hC.le (h k).2
  obtain ⟨m,hl,hs⟩ := (hlong.and hshort).exists
  refine ⟨d,m,C,1 / ((m:ℝ) + 1),hd,hC,by positivity,?_⟩
  intro n hn I _ _ p hp h hh hu i k
  exact ⟨hl k n hn p hp h hh hu i,hs k n hn p hp h hh hu i⟩

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Depletion.Local
end
