module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Fourth.Tail.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Fourth.Tail.Markov
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin

/-!
# A geometric bound for the number of active components

The two collars may be observed in any free finite volume containing
the annulus. The buffer at each boundary allows freezing every exterior
bond without freezing any amplitude at a source patch.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Tail

open Construction StatisticalMechanics Filter MeasureTheory NonGaussian
open StatisticalMechanics.PhaseDiagram.XY.Current (internalBonds)
open scoped Topology
open Classical

open WallGate WallGate.Angle

variable {t u s L n r R : ℕ} {Ω : Finset Site} {x y : Site} {i : Fin 2}

theorem annulus_tail {σ C K : ℝ} (hσ : 0 < σ) (hC : 0 ≤ C)
    (hp : Thin.PowerOne σ C K) :
    ∃ P : ℝ, 0 < P ∧ ∀ᶠ s : ℕ in atTop, ∀ u L : ℕ, 2 * (u+1) ≤ s → 16 * s ≤ L →
      ∀ Ω : Finset Site, annulus u L ⊆ Ω →
        Band.Tail (Report.freeLaw Ω) (annulus u L) s L P := by
  have hT : (1:ℝ) ≤ (1024:ℝ)^4 := by norm_num
  obtain ⟨d, hd, hk, hprice⟩ := Stage.choose_divisor hσ C K (zero_lt_one.trans_le hT)
  refine ⟨4 * Stage.patchCost d, mul_pos (by norm_num) (Stage.patchCost_pos d), ?_⟩
  filter_upwards [eventually_ge_atTop (2*d)] with s hs u L hu hL Ω ha
  exact markov (end_moment hT hσ hC hp hd hk hprice hu hs hL ha)

theorem collarTail_of_power {σ C K : ℝ} (hσ : 0 < σ) (hC : 0 ≤ C)
    (hp : Thin.PowerOne σ C K) :
    ∃ P : ℝ, 0 < P ∧ Band.CollarTailAll P := by
  obtain ⟨P, hP, hs⟩ := annulus_tail hσ hC hp
  obtain ⟨N, hN⟩ := eventually_atTop.1 hs
  refine ⟨P, hP, ?_⟩
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 1] with t ht ht' u hu hu' L hL n hn
  exact hN (64*t) (by omega) (4*u) L (by omega) (by omega) (window t n)
    (inc_window hu (by omega : L ≤ n))

theorem collarTail (h : Current.BoundedTwist) : ∃ P : ℝ, 0 < P ∧ Band.CollarTailAll P := by
  obtain ⟨σ, C, K, hσ, hC, _, hp, _⟩ := Thin.power h
  exact collarTail_of_power (by linarith : 0 < σ) hC.le hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Tail
end
