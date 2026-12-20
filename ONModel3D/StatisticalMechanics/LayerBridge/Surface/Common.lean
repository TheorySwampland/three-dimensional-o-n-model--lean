module

public import ONModel3D.StatisticalMechanics.LayerBridge.Surface.Spacing

/-! Keep the same spacing in the reverse entropy estimate and the upper
bound for adjacent rows, os/vector/surface.md, lines 12–40, and
os/vector/bridge.md, lines 97–118. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface

open Filter MeasureTheory
open scoped Topology
open PhaseDiagram LayerChain Separation Strip

variable {N : ℕ+} {i j : Fin N} {k : Fin 3} {β : ℝ}

theorem simultaneous (h : ProjectionRate i j β k) (hij : i ≠ j) (hN : 2 ≤ N.val)
    (hβ : 0 < β) (hm : spontaneousMagnetization N β = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℕ, ∀ᶠ L : ℕ in atTop,
      reverseEntropy (face k L) hβ.le (isotropicState N β) r ≤ ε * (face k L).card ∧
      ∃ ν : ProbabilityMeasure (SpinConfiguration N),
        PairUpper k (face k L) 0 (1+r) (isotropicState N β) ν (ε * (face k L).card) := by
  have ht := (isotropicState_spec N β).1
  have hg := (isotropicState_spec N β).2.1
  have hp : 0 < ε/6 := by positivity
  obtain ⟨w, hw, he⟩ := ((spaced_windows h hij hN hβ hp).and
    (wired_bound hij hβ hm ht hg hp)).exists
  let r := 100*w
  refine ⟨r, ?_⟩
  filter_upwards [hw, (tendsto_wall β k r).eventually (gt_mem_nhds hp)] with L hL hwall
  obtain ⟨hd, hs, hl, hu, ha⟩ := hL
  refine ⟨?_, _, pair_upper_mono ha
    (mul_le_mul_of_nonneg_right (by linarith only [hε]) (area_pos k L).le)⟩
  have g : face k L ⊆ slab k L 0 w := fun x hx => hd x hx (Patch.self_mem_cell w x)
  obtain ⟨P⟩ := (wiredAngles hij β (slab k L 0 w)).row_density hij hg g
  obtain ⟨Q⟩ := (freeAngles i j β (slab k L 0 (w+1))).row_density hij hg hs
  obtain ⟨R⟩ := rows_nonempty (k := k) (B := face k L) ht hg
    (fun _ hx => (Finset.mem_filter.mp hx).2) (show (0:ℤ) < 0+1+r by omega)
    (show (0:ℤ)+1+r < 0+(2*r:ℕ)+2 by omega)
  obtain ⟨hc⟩ := R.comparison P Q hg (by simpa only [zero_add] using hl)
    (by simpa only [zero_add] using hu) (he hd)
  refine (hc.bound hβ.le ht hg).trans ?_
  have hw' := (div_lt_iff₀ (area_pos k L)).mp hwall
  linarith only [hw']

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface
end
