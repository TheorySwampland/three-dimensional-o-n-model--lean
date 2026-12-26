module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Closure.Section
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Closure.Scale

/-! The four-plane comparison supplies the rate step required for the
free-boundary conclusion at zero spontaneous magnetization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Closure

open Filter PhaseDiagram
open Five.Closure (p p_gt scale scale_pos)
open Moderate.Closure (bulk_le_of_section free_of_step)

variable {N : ℕ+} {β : ℝ} {i j : Fin N} {hN : 8 ≤ N.val}

theorem Comparison.step (h : Comparison β i j hN) (hβ : 0 < β) (hij : i ≠ j) :
    Moderate.RateStep β i j := by
  obtain ⟨C,hC,T,hT,hh⟩ := h
  obtain ⟨U,hU,hu⟩ := choose width_pos width_lt
  have hp := zero_lt_one.trans p_gt
  refine ⟨gain,width,power-2*width,p*C/2,min T (min U 1),gain_pos,gain_lt,
    width_lt,power_gt,by positivity,lt_min hT (lt_min hU one_pos),?_⟩
  intro t ht ht'
  obtain ⟨htT,hu'⟩ := lt_min_iff.mp ht'
  obtain ⟨htU,ht1⟩ := lt_min_iff.mp hu'
  obtain ⟨l,hl,hl',hw⟩ := hu t ht htU
  have hw₀ := scale_pos l ht
  refine ⟨scale l t,hl,hl',hw,bulk_le_of_section (Large.Charge.rateBounded hβ.le hij)
    gain_pos ht ht1.le hw₀ hw ?_⟩
  filter_upwards [hh t ht htT l hw] with k hk
  exact normal hC ht hl (section_le (m := 4) hN (by omega) hβ hij ht ht1.le hw₀ hw hk)

theorem Comparison.free (h : Comparison β i j hN) (hβ : 0 < β)
    (hz : spontaneousMagnetization N β = 0) (hij : i ≠ j) :
    IsFreeBoundaryState β (isotropicState N β) :=
  free_of_step hβ hz hij (h.step hβ hij)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Closure
end
