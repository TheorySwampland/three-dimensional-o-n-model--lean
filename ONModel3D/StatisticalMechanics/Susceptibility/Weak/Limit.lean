module

public import ONModel3D.StatisticalMechanics.Susceptibility.Weak.Convergence
public import ONModel3D.StatisticalMechanics.Susceptibility.Bulk.Scale
public import ONModel3D.StatisticalMechanics.Susceptibility.Tail.Definition

/-! Uniform mass estimate on each intermediate octave of the one-coordinate
displacement, from the finite weak-field shell estimate. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Weak

open Filter

theorem octave {N : ℕ+} {i j k l : Fin N} {β : ℝ} (axes : Torus.Axes i j k l)
    (hβ : 0 < β) (hm : Annulus.Input β i j 2) (ht : Shell N β) : Tail.Octave β i j := by
  obtain ⟨B, hB, hmoment⟩ := hm
  obtain ⟨D, hD, hselect⟩ := Bulk.selection
  obtain ⟨C, hC, hshell⟩ := ht (B+D) (add_pos hB hD)
  have hN : 2 ≤ N.val := (by decide : 2 ≤ 5).trans axes.size
  refine ⟨C, hC, ?_⟩
  filter_upwards [hmoment, hselect] with s hm' hs h hh hh' he a ha ha'
  obtain ⟨n, hn, hp, hJ, hQ⟩ := hs hN axes.ij hβ hh he
  have htrial := frequently_small axes hβ hh hh' he hp hn ha ha'
    (lt_add_of_pos_right B hD) (lt_add_of_pos_left D hB) (hm' h hh hh' he) hJ hQ
  refine le_of_tendsto_of_frequently (tendsto_shell hN axes.ij hβ hh a) (htrial.mono ?_)
  rintro L ⟨P, hK, hP⟩
  rw [← hK]
  exact hshell P hP

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Weak
