module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Skew

/-! Face-diagonal reflection on the two-sheeted torus. At either fixed
height the sheet displacement vanishes modulo the short period. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Filter StatisticalMechanics.PhaseDiagram
open QFTInfra.LatticeMaximalCorrelation (diagonalReflection)
open scoped Topology

variable (k : ℕ) (i j : Fin 3) (ε : ℤ)

def skewSide : Set (SkewTorus k j) :=
  {x | 0 < x.1.val ∧ x.1.val < 2^(k+2)}

theorem skewFlip_mem (x : SkewTorus k j) :
    skewFlip k i j x ∈ skewSide k j ↔ 2^(k+2) < x.1.val := by
  change 0 < (-x.1).val ∧ (-x.1).val < 2^(k+2) ↔ _
  simpa only [axisSide,Set.mem_ofPred_eq,axisFlip_apply,ite_true] using
    axisFlip_mem (k+1) 0 (fun _ => x.1)

def skewMirror : Mirror (SkewTorus k j) where
  flip := skewFlip k i j
  twice := skewFlip_twice k i j
  side := skewSide k j
  disjoint x hx := mt (skewFlip_mem k i j x).mp (not_lt_of_ge hx.2.le)
  fixed x hx hy := by
    rw [skewFlip_mem] at hy
    change ¬(0 < x.1.val ∧ x.1.val < 2^(k+2)) at hx
    have hh : -x.1 = x.1 ∧ reduceHeight k x.1 = 0 := by
      by_cases hz : x.1 = 0
      · simp [hz]
      have hp := ZMod.val_pos.mpr hz
      have he : x.1.val = 2^(k+2) := by omega
      refine ⟨ZMod.val_injective _ ?_, reduceHeight_half k x.1 he⟩
      rw [ZMod.neg_val,ite_eq_right hz,he,show 2^(k+3) = 2^(k+2)*2 from pow_succ 2 (k+2)]
      omega
    change skewFlipFun k i j x = x
    simp [skewFlipFun,hh.1,hh.2]

private theorem sameHalf_succ (x y : SkewTorus k j) (h : y.1 = x.1 + 1) :
    (skewMirror k i j).SameHalf x y := by
  simp only [Mirror.SameHalf,skewMirror,skewFlip_mem]
  simp only [skewSide,Set.mem_ofPred_eq,h]
  have ha := axis_sameHalf (k+1) 0 (fun _ => x.1) 0
  simp only [Mirror.SameHalf,axisMirror,axisFlip_mem] at ha
  simpa only [axisSide,Set.mem_ofPred_eq,dyadicProjection_step,Pi.add_apply,
    Pi.single_eq_same] using ha

theorem skew_sameHalf (hij : i ≠ j) (hε : ε = 1 ∨ ε = -1)
    (x : SkewTorus k j) (l : Fin 3) :
    (skewMirror k i j).SameHalf x (x + skewProjection k i j ε (Pi.single l 1)) := by
  let y := x + skewProjection k i j ε (Pi.single l 1)
  have hstep : y.1 = x.1 + 1 ∨ x.1 = y.1 + 1 ∨ x.1 = y.1 := by
    by_cases hi : i = l
    · subst l
      left
      simp [y,skewProjection,hij.symm]
    by_cases hj : j = l
    · subst l
      rcases hε with rfl | rfl <;> simp [y,skewProjection,hi]
    · right
      right
      simp [y,skewProjection,hi,hj]
  rcases hstep with h | h | h
  · exact sameHalf_succ k i j x y h
  · have hr := sameHalf_succ k i j y x h
    rcases hr with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · exact .inl ⟨h2,h1⟩
    · exact .inr ⟨h2,h1⟩
  · change (skewMirror k i j).SameHalf x y
    simp only [Mirror.SameHalf,skewMirror,skewFlip_mem]
    simp only [skewSide,Set.mem_ofPred_eq,h]
    omega

theorem skew_splits (hij : i ≠ j) (hε : ε = 1 ∨ ε = -1) (N : ℕ+) :
    (skewMirror k i j).Splits (torusEnergy (N := N) (skewProjection k i j ε)) := by
  apply Mirror.splits_torusEnergy _ _ (skew_sameHalf k i j ε hij hε)
  intro ω
  simpa only [zero_add,Function.comp_def,skewMirror] using
    torusEnergy_affine _ _ _ (preservesBonds_skew k i j ε hij hε) 0 ω

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- This limit may be taken along arbitrary diverging periods and
inverse temperatures. The same state must also have cubic symmetry
for the final extension to local L². -/
theorem diagonal_of_skew (hij : i ≠ j) (hε : ε = 1 ∨ ε = -1)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {t : ℕ → ℝ}
    (hu : Tendsto (fun d => torusState N (t d) (skewProjection (φ d) i j ε)) atTop (𝓝 ν)) :
    ContinuousReflection ν {x | 0 ≤ x i + ε * x j} (diagonalReflection i j ε 0) := by
  apply continuousReflection_of_tendsto hu
  intro A hA hH F hc hd
  have hh : ∀ᶠ k : ℕ in atTop, ∀ x ∈ A, (skewMirror k i j).flip (skewProjection k i j ε x) ∉
      (skewMirror k i j).side := by
    apply (eventually_all_finite hA).mpr
    intro x hx
    have hsucc : Tendsto (fun k : ℕ => k+1) atTop atTop := tendsto_add_atTop_nat 1
    filter_upwards [hsucc.eventually (eventually_height_lt (x := x i + ε * x j) (hH hx))]
      with k hk
    exact mt (skewFlip_mem k i j (skewProjection k i j ε x)).mp (not_lt_of_ge hk.le)
  filter_upwards [hφ.eventually hh] with d hh'
  exact (skewMirror (φ d) i j).torusState_nonneg (skewProjection (φ d) i j ε) (t d)
    (skew_splits (φ d) i j ε hij hε N) (project_diagonal (φ d) i j ε hij hε) hh' F hc hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
