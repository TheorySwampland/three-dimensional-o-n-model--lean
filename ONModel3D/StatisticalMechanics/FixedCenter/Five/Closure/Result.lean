module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Closure.Scale

/-! The two limits convert the finite comparison into the one-plane rate step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Closure

open Filter MeasureTheory LeeYang PhaseDiagram
open LayerBridge.Capacity (exchange)
open Large (action prismMap uniform rate side prismGain torusGain)
open Large.Plane (localRatio familyRatio)
open Large.Charge (pairFamily)
open scoped Topology

variable {N : ℕ+} {β : ℝ} {i j : Fin N}

open Moderate.Closure (exists_scale eventually_small log_familyRatio_le bulk_le_of_section free_of_step)
variable {t w C : ℝ} {l M : ℕ}

variable {hN : 10 ≤ N.val}

theorem Comparison.step (h : Comparison β i j hN) (hβ : 0 < β) (hij : i ≠ j) :
    Moderate.RateStep β i j := by
  obtain ⟨C,hC,T,hT,hh⟩ := h
  obtain ⟨U,hU,hu⟩ := choose
  have hp := zero_lt_one.trans p_gt
  refine ⟨gain,width,power-2*width,2*p*C/5,min T (min U 1),gain_pos,gain_lt,
    width_lt,power_gt,by positivity,lt_min hT (lt_min hU one_pos),?_⟩
  intro t ht ht'
  obtain ⟨htT,hu'⟩ := lt_min_iff.mp ht'
  obtain ⟨htU,ht1⟩ := lt_min_iff.mp hu'
  obtain ⟨l,hl,hl',hw⟩ := hu t ht htU
  have hw₀ := scale_pos l ht
  refine ⟨scale l t,hl,hl',hw,bulk_le_of_section (Large.Charge.rateBounded hβ.le hij)
    gain_pos ht ht1.le hw₀ hw ?_⟩
  filter_upwards [hh t ht htT l hw] with k hk
  exact normal hC ht hl (section_le hN hβ hij ht ht1.le hw₀ hw hk)

theorem Comparison.free (h : Comparison β i j hN) (hβ : 0 < β)
    (hz : spontaneousMagnetization N β = 0) (hij : i ≠ j) :
    IsFreeBoundaryState β (isotropicState N β) :=
  free_of_step hβ hz hij (h.step hβ hij)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Closure
end
