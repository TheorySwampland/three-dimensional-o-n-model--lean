module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Charge.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Word.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice.Translate

/-! The reflection comparison for harmonic words on a row of the
return construction. Only the reflection positivity and the Fourier
sign of that individual row enter the proof. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Active

open Filter MeasureTheory ProbabilityTheory NonGaussian Harmonic Harmonic.Word
open Collision (State)
open QFTInfra.LatticeMaximalCorrelation (Normal)

variable {ι κ : Type} [Fintype ι] [Fintype κ] {ν : State}
    {x : ι → Site} {y : κ → Site} {n : Normal} {d : ℤ}

private theorem score_eq (hν : Active ν) (R : ℕ) (n : Normal)
    (d : ℤ) (j : ℕ) (q : ι → Label) (s : κ → Label) (x : ι → Site) (y : κ → Site) (b : Bool) :
    score ν R q s x (n.mirror (d-j) ∘ y) b =
      n.pair ν.toMeasure d (part ν R q x b) (part ν R s y b) j +
        (∫ σ, part ν R q x b σ ∂ν.toMeasure) * (∫ σ, part ν R s y b σ ∂ν.toMeasure) := by
  have hm := hν.regular.reflection
  have hv := n.mirror_preserving hm (d-j)
  have he := integral_map hv.measurable.aemeasurable
    (f := part ν R s y b) (μ := ν.toMeasure) (by rw [hv.map_eq]; exact (part_cont ..).aestronglyMeasurable)
  rw [hv.map_eq] at he
  change _ = covariance (part ν R q x b) (n.reflect (d-j) (part ν R s y b)) ν.toMeasure + _
  rw [covariance_eq_sub (local_part ..).memLp (n.mem_reflect hm _ (local_part ..).memLp)]
  have hmean : (∫ σ, n.reflect (d-j) (part ν R s y b) σ ∂ν.toMeasure) =
      ∫ σ, part ν R s y b σ ∂ν.toMeasure := he.symm
  rw [hmean,sub_add_cancel]
  simp only [score,part_map]
  rfl


private theorem part_nonneg (h : Above n d x) (hν : Active ν)
    (R : ℕ) (q : ι → Label) (b : Bool) :
    0 ≤ n.pair ν.toMeasure d (part ν R q x b) (part ν R q x b) 0 :=
  n.pair_nonneg hν.regular.reflection (Set.finite_range x) h.support (local_part ..) _

private theorem part_score (_h : Above n d x) (hν : Active ν)
    (R : ℕ) (q : ι → Label) (b : Bool) :
    n.pair ν.toMeasure d (part ν R q x b) (part ν R q x b) 0 ≤
      score ν R q q x (n.mirror d ∘ x) b := by
  have he := score_eq hν R n d 0 q q x x b
  simp only [Nat.cast_zero,sub_zero] at he
  rw [he]
  exact le_add_of_nonneg_right (mul_self_nonneg _)

private theorem part_bound (h : Above n d x) (hν : Active ν)
    (R : ℕ) (q : ι → Label) (b : Bool) :
    n.pair ν.toMeasure d (part ν R q x b) (part ν R q x b) 0 ≤
      diagonal ν R n d q x := by
  rw [diagonal,joined]
  exact (part_score h hν R q b).trans (by
    cases b
    · exact le_add_of_nonneg_left ((part_nonneg h hν R q true).trans (part_score h hν ..))
    exact le_add_of_nonneg_right ((part_nonneg h hν R q false).trans (part_score h hν ..)))

private theorem compare_part (hν : Active ν)
    (hx : Above n d x) (hy : Above n d y) (q : ι → Label) (s : κ → Label)
    (R j t : ℕ) (b : Bool) :
    |score ν R q s x (n.mirror (d-j) ∘ y) b -
      score ν R q s x (n.mirror (d-↑(j+t)) ∘ y) b| ≤
        (t:ℝ)/(2*j+1) * Real.sqrt (diagonal ν R n d q x * diagonal ν R n d s y) := by
  rw [score_eq hν,score_eq hν,add_sub_add_right_eq_sub]
  refine (n.pair_diff_span_le hν.regular.reflection (Set.finite_range x) hx.support
    (Set.finite_range y) hy.support (local_part ..) (local_part ..) j t).trans ?_
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul
    (part_bound hx hν R q b) (part_bound hy hν R s b) (part_nonneg hy hν ..) (hν.kernel_nonneg ..))) (by positivity)


theorem travel (hν : Active ν) {j : ℕ}
    (hx : Above n d x) (hy : Above n d (n.mirror (d-j) ∘ y))
    (R m : ℕ) (q : ι → Label) (s : κ → Label) :
    |kernel ν R (Sum.elim q s) (Sum.elim x y) -
      kernel ν R (Sum.elim q s) (Sum.elim x fun i => (-(m:ℤ)) • n.v + y i)| ≤
      2 * ((m:ℝ)/(2*j+1) * Real.sqrt (diagonal ν R n d q x *
        diagonal ν R n d (Label.flip ∘ s) (n.mirror (d-j) ∘ y))) := by
  let Y := n.mirror (d-j) ∘ y
  have hu : n.mirror (d-j) ∘ Y = y := by funext i; exact n.mirror_mirror _ _
  have hv : n.mirror (d-↑(j+m)) ∘ Y = (fun i => (-(m:ℤ)) • n.v + y i) := by
    funext i
    unfold Y
    rw [Function.comp_apply,Function.comp_apply,Normal.mirror_comp,
      show d-↑(j+m)-(d-j) = -(m:ℤ) by omega]
  have hf : Label.flip ∘ (Label.flip ∘ s) = s := by
    funext i
    simp only [Function.comp_apply]
    cases s i <;> rfl
  have hb (b : Bool) := compare_part hν hx hy q (Label.flip ∘ s) R j m b
  conv_lhs => rw [← hf,joined,joined,add_sub_add_comm]
  rw [two_mul]
  have hh := add_le_add (hb true) (hb false)
  unfold Y at hu hv
  rw [hu,hv] at hh
  exact (abs_add_le ..).trans hh


open StatisticalMechanics StatisticalMechanics.PhaseDiagram NonGaussian.Threshold

theorem value_shift (hν : Active ν) (q : κ → Label) (x : κ → Site) (e : Site) :
    Harmonic.value ν q (fun k => e+x k) = Harmonic.value ν q x := by
  have hc : Continuous fun σ : SpinConfiguration 2 =>
      XY.re (Harmonic.product q x fun i => XY.point (σ i)) :=
    XY.continuous_re.comp ((map_continuous (Harmonic.product q x)).comp
      (continuous_pi fun i => XY.point.continuous.comp (continuous_apply i)))
  have h := integral_translate e ν hc
  rw [(translationInvariant_iff _).mp hν.regular.reflection.stationary e] at h
  change _ = ∫ σ, XY.re (Harmonic.product q x fun i => XY.point (σ i)) ∂ν.toMeasure
  rw [h]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  exact congrArg XY.re (Bridge.Chain.Lattice.product_shift q x e fun i => XY.point (σ i)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Active
