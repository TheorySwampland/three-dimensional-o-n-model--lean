module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit.Walk
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle.Formula
import Mathlib.Tactic

/-! The open paths in the radii and in the squared radii, plateau/hit.md, (1). The mass of
the paths of one bridge which spend no time in an observed set is at least twice the weight
of the open paths which avoid this set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit

open Filter MeasureTheory Set Function
open scoped ENNReal Topology
open Graph.Bridge
open QuantumFieldTheory.SpinField.NonGaussian
open QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain
open FixedCenter.Large.Wick (summable_walk)

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] {N : ℕ+} {i j : Fin N}
  {u v : E → I} {J : E → ℝ} {q : I → ℝ}

variable (h : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (S : Finset I)

include h in
/-- The weight of the open paths which avoid a set, by the kernel without its bonds. -/
theorem avoid_le (y z : I) :
    ENNReal.ofReal (2 * Stiffness.Predict.avoidKernel (N := N) (couple u v J) 0 S y z) ≤
      act (bare (graph u v (cut u v J S) (cut_nonneg u v hJ S)) y z)
        (vacancy (graph u v J hJ) i j) 1 / vacancy (graph u v J hJ) i j 1 := by
  let K := Stiffness.Markov.off (couple u v J) (S : Set I)
  let G := Stiffness.Mark.pin (Stiffness.Predict.vacuum (N := N) (couple u v J) 0) z
  set c := Duration.Cut.scale i j ^ Fintype.card I
  set A := act (bare (graph u v (cut u v J S) (cut_nonneg u v hJ S)) y z)
    (vacancy (graph u v J hJ) i j) 1
  set W := vacancy (graph u v J hJ) i j 1
  have hone : ∀ x : I, (0:ℝ) < (1 : I → ℝ) x := fun _ => one_pos
  have hs : (fun x : I => √((1 : I → ℝ) x)) = 1 := funext fun _ => Real.sqrt_one
  have hP : product (1 : I → ℝ) = 1 := by simp [product]
  have hc0 : c ≠ 0 := pow_ne_zero _ (Duration.Cut.scale_ne_zero i j)
  have hct : c ≠ ⊤ := ENNReal.pow_ne_top (Duration.Cut.scale_ne_top i j)
  have hZ : 0 < Stiffness.Predict.vacuum (N := N) (couple u v J) 0 1 :=
    Stiffness.Predict.vacuum_pos fun _ => one_ne_zero
  have hv : ENNReal.ofReal (Stiffness.Predict.vacuum (N := N) (couple u v J) 0 1) = c * W := by
    have h1 := vacuum_vacancy (N := N) (u := u) (v := v) h hJ hone
    rwa [hs, hP, ENNReal.ofReal_one, mul_one] at h1
  have cG (x : I) : Continuous (G x) := Stiffness.Predict.continuous_pin_vacuum z x
  have h1 : ENNReal.ofReal (FixedCenter.Large.Wick.path K G y 1) ≤ c * ENNReal.ofReal (1 / 2) * A := by
    have h2 := (summable_walk (J := K) cG y 1).hasSum.tendsto_sum_nat
    refine le_of_tendsto ((ENNReal.continuous_ofReal.tendsto _).comp h2) (.of_forall fun n => ?_)
    have h3 := walks_le (N := N) (u := u) (v := v) h hJ S z n y 1 hone
    rwa [hs, hP, mul_one] at h3
  have h2 : Stiffness.Predict.avoidKernel (N := N) (couple u v J) 0 S y z ≤
      FixedCenter.Large.Wick.path K G y 1 / Stiffness.Predict.vacuum (N := N) (couple u v J) 0 1 := by
    rw [Stiffness.Predict.avoidKernel]
    refine div_le_div_of_nonneg_right ?_ hZ.le
    rw [Stiffness.Markov.avoiding]
    split_ifs
    · exact FixedCenter.Large.Wick.path_nonneg (Stiffness.Markov.off_nonneg (couple_nonneg hJ) _)
        (Stiffness.Predict.pin_vacuum_nonneg z) y 1
    · exact le_rfl
  refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h2 zero_le_two)).trans ?_
  rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_div_of_pos hZ, hv, ← mul_div_assoc]
  refine (ENNReal.div_le_div_right (mul_le_mul_right h1 _) _).trans_eq ?_
  have h4 : ENNReal.ofReal 2 * (c * ENNReal.ofReal (1 / 2) * A) = c * A := by
    have h5 : ENNReal.ofReal 2 * ENNReal.ofReal (1 / 2) = 1 := by
      rw [← ENNReal.ofReal_mul zero_le_two]
      norm_num
    calc _ = ENNReal.ofReal 2 * ENNReal.ofReal (1 / 2) * (c * A) := by ring
      _ = _ := by rw [h5, one_mul]
  rw [h4]
  exact ENNReal.mul_div_mul_left _ _ hc0 hct

/-- The paths without the bonds of a set spend no time in it. -/
theorem act_cut_le (h : i ≠ j) {y : I} (hy : y ∉ S) (z : I) :
    act (bare (graph u v (cut u v J S) (cut_nonneg u v hJ S)) y z)
        (vacancy (graph u v J hJ) i j) 1 / vacancy (graph u v J hJ) i j 1 ≤
      Circle.path u v hJ i j y z {T | ∀ s ∈ S, T s = 0} := by
  let W := vacancy (graph u v J hJ) i j
  have hone : ∀ x : I, (0:ℝ) < (1 : I → ℝ) x := fun _ => one_pos
  have hW0 : W 1 ≠ 0 := vacancy_ne_zero h hJ hone
  have hWt : W 1 ≠ ⊤ := vacancy_ne_top h hJ hone
  have hW : Measurable W := measurable_vacancy _ i j
  let A : Set (I → ℝ) := {T | ∀ s ∈ S, T s = 0}
  have hA : MeasurableSet A := by
    simp only [A, ofPred_forall]
    exact MeasurableSet.iInter fun s => MeasurableSet.iInter fun _ =>
      measurableSet_eq_fun (measurable_pi_apply s) measurable_const
  have hd := measurable_density (graph u v J hJ) i j
  let D : (I → ℝ) → ℝ≥0∞ := A.indicator (density (graph u v J hJ) i j)
  have hD : Measurable D := hd.indicator hA
  let F : Reading I := fun r => D (1 - r)
  have hF : Measurable F := hD.comp (measurable_const.sub measurable_id)
  have e1 : Circle.path u v hJ i j y z A = act (bare (graph u v J hJ) y z) F 1 := by
    rw [Circle.path, withDensity_apply _ hA, ← lintegral_indicator hA]
    refine (lintegral_raw (graph u v J hJ) (Pi.single y 1) (Pi.single z 1) hD).trans ?_
    rw [mix_apply]
    simp [Pi.single_apply, apply_ite ENNReal.ofReal, ite_mul]
    rfl
  rw [e1, ENNReal.div_le_iff hW0 hWt, mul_comm, ← act_scale _ hF]
  refine tsum_le_tsum fun w => ?_
  cases w with
  | nil => simp [bare]
  | cons a w =>
    rw [bare, bare]
    by_cases ha : a = y ∧ Bridge.finish a w = z
    · rw [ite_eq_left ha, ite_eq_left ha]
      have h1 := rate_cut_le u v hJ S w a
      by_cases hw : ∀ c ∈ w, c ∉ S
      · rw [ite_eq_left hw] at h1
        have hw' : ∀ c ∈ a :: w, c ∉ S := fun c hc => by
          rcases List.mem_cons.mp hc with rfl | hc
          · rw [ha.1]; exact hy
          · exact hw c hc
        have h2 := integrate_congr (F := W) (G := fun r => W 1 * F r) S hw' (q₀ := 1)
          (fun r hr hr1 hrS => by
            have h3 : (1 - r) ∈ A := fun s hs => by
              rw [Pi.sub_apply, hrS s hs, Pi.one_apply, sub_self]
            have h4 : (1 - r) ∈ below (1 : I → ℝ) := fun x => by
              rw [Pi.sub_apply]
              linarith [hr x]
            simp only [F, D]
            rw [indicator_of_mem h3, density, indicator_of_mem h4, sub_sub_cancel]
            exact (ENNReal.mul_div_cancel hW0 hWt).symm) (q := 1) hone (fun _ => le_rfl) fun _ _ => rfl
        change _ * integrate (a :: w) W 1 ≤ _
        rw [h2]
        exact mul_le_mul_left h1 _
      · rw [ite_eq_right hw] at h1
        rw [nonpos_iff_eq_zero.mp h1, zero_mul]
        exact zero_le
    · rw [ite_eq_right ha, zero_mul]
      exact zero_le

/-- The mass of the paths of one bridge which avoid a set is at least twice the weight of
the open paths which avoid it. -/
theorem avoid_le_path (h : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (S : Finset I) {y : I} (hy : y ∉ S) (z : I) :
    ENNReal.ofReal (2 * Stiffness.Predict.avoidKernel (N := N) (couple u v J) 0 S y z) ≤
      Circle.path u v hJ i j y z {T | ∀ s ∈ S, T s = 0} :=
  (avoid_le h hJ S y z).trans (act_cut_le hJ S h hy z)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit
end
