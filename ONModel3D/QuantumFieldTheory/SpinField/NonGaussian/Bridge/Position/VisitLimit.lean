module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Kernel.Triangle.Translation
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Kernel.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Kernel.Axis

/-! For the one-visit coefficient, take charge two at the origin,
charge minus one at the moving site, and a second negative unit charge
at a remote sink. The reflected sink has to be read with the original
two-point denominator. The fixed displacement estimate supplies that
change of denominator on a single escaping sequence. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arm

open Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open QFTInfra.LatticeMaximalCorrelation (Normal)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold
  (beta_pos free_boundary reflected)
open scoped Topology

variable {β : ℝ} [IsBoundaryPhase β] {ν : ProbabilityMeasure (SpinConfiguration 2)} {P : Site → ℝ}

theorem pairReading_origin (ν : ProbabilityMeasure (SpinConfiguration 2)) (x b : Site) :
    Charge.pairReading ν 2 1 0 x none (some b) = fourPoint ν 0 0 x b := by
  rw [Charge.pairReading,fourPoint]
  apply integral_congr_ae
  filter_upwards with σ
  rw [Position.insertion_apply]
  simp only [Position.value,pow_one,sq,div_eq_mul_inv,mul_inv,one_mul,mul_assoc]

theorem mirrorSum_origin (ν : ProbabilityMeasure (SpinConfiguration 2))
    (T : Site → Site) (x b : Site) :
    Charge.mirrorSum ν T 2 1 0 x none (some b) =
      2 * (fourPoint ν 0 0 x b + fourPoint ν 0 0 x (T b)) := by
  simp only [Charge.mirrorSum,Option.map_none,Option.map_some,pairReading_origin]
  ring

theorem reflected_denominator (hν : IsFreeBoundaryState β ν) (n : Normal) (k : ℤ)
    (x b : Site) :
    spinTwoPoint ν (x - n.mirror k b) = spinTwoPoint ν (b + -n.mirror k x) := by
  have hr := (reflected hν).1
  have hm := n.mirror_preserving hr k
  have he := integral_map hm.aemeasurable (continuous_spin_inner 2 (n.mirror k x) b).aestronglyMeasurable
  rw [hm.map_eq] at he
  simp only [Function.comp_apply,Normal.mirror_mirror,integral_spin_inner_eq hr.stationary] at he
  rw [← sub_eq_add_neg,he,← neg_sub,spinTwoPoint_neg hr.stationary]

theorem IsVisit.tendsto_mirror (hP : IsVisit β P) (n : Normal) (k : ℤ)
    {b : ℕ → Site} (hb : Tendsto b atTop cofinite) (x : Site)
    (hshift : Tendsto (fun j => spinTwoPoint (XY.freeState β) (b j + -n.mirror k x) /
      spinTwoPoint (XY.freeState β) (b j)) atTop (𝓝 1)) :
    Tendsto (fun j => fourPoint (XY.freeState β) 0 0 x (n.mirror k (b j)) /
      spinTwoPoint (XY.freeState β) (b j)) atTop (𝓝 (P x)) := by
  have hj : Function.Injective (fun a : Site => x - n.mirror k a) :=
    fun _ _ h => (n.mirror_involutive k).injective (sub_right_inj.mp h)
  have ht := ((hP x).comp (hj.tendsto_cofinite.comp hb)).mul hshift
  rw [mul_one] at ht
  have hr := (reflected (free_boundary (β := β))).1
  refine ht.congr' (Eventually.of_forall fun j => ?_)
  simp only [Function.comp_apply]
  rw [← reflected_denominator free_boundary,div_mul_div_cancel₀ (spinTwoPoint_pos beta_pos _).ne',
    fourPoint_origin_eq_visitMoment hr.stationary hr.cubic]

/-- The chosen site and zero must lie on the same closed side.
A second remote endpoint is used only inside the folded comparison. -/
theorem IsVisit.mirror_le (hP : IsVisit β P) (n : Normal) (k : ℤ)
    (hL : (Charge.latticeFold n k).Lattice) (x : Site)
    (hs : (Charge.latticeFold n k).commonSide 0 x) : P (n.mirror k x) ≤ P x := by
  obtain ⟨b,hb,hshift⟩ := boundary_shift_sequence β
  let μ := XY.freeState β
  have ht (y : Site) : Tendsto (fun j =>
      fourPoint μ 0 0 y (b j) / spinTwoPoint μ (b j) +
      fourPoint μ 0 0 y (n.mirror k (b j)) / spinTwoPoint μ (b j))
      atTop (𝓝 (P y + P y)) :=
    (hP.tendsto_origin hb y (hshift (-y))).add
      (hP.tendsto_mirror n k hb y (hshift (-n.mirror k y)))
  have hfin (j : ℕ) := Charge.mirrorSum_le (Charge.latticeFold n k) hL (beta_pos (β := β)).le
    free_boundary (k := 2) (m := 1) (.inr rfl) (.inl rfl) hs none (some (b j))
  have hlim : P (n.mirror k x) + P (n.mirror k x) ≤ P x + P x := by
    refine le_of_tendsto_of_tendsto (ht _) (ht _) ?_
    filter_upwards with j
    have h := hfin j
    rw [mirrorSum_origin,mirrorSum_origin] at h
    rw [← add_div,← add_div]
    exact div_le_div_of_nonneg_right (le_of_mul_le_mul_left h zero_lt_two)
      (spinTwoPoint_pos beta_pos _).le
  linarith only [hlim]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arm
