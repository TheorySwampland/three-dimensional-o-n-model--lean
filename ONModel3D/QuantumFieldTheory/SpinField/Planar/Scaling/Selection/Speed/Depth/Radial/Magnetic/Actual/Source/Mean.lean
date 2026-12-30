module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Source.Charge
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Growth of a hidden state difference under the true lattice law. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Source

open Finset MeasureTheory Critical Stress.Fixed Stress.Fixed.Construction
open NonGaussian (betaChi)
open Chain.Scale.Report.Gain.Carrier.Spin

local notation "Ω" => SpinConfiguration 2
local notation "θ" => StatisticalMechanics.shift (N := 2)

variable {ν : ProbabilityMeasure Ω} (hν : IsFreeBoundaryState betaChi ν) {X Y : Ω → ℝ}

include hν in
theorem gather_mean (hX : IsBoundedObservable X) (t m : ℕ) :
    ∫ σ, |gather t m X σ| ∂ν.toMeasure ≤ (box m).card*∫ σ, |X σ| ∂ν.toMeasure := by
  have hi (e : Site) : Integrable (fun σ => |X (θ (t • e) σ)|) ν.toMeasure :=
    ((shift_bounded hX _).integrable _).abs
  refine (integral_mono ((gather_bounded t m hX).integrable _).abs
    (integrable_finsetSum _ fun e _ => hi e) fun σ => gather_abs t m X σ).trans ?_
  rw [integral_finsetSum _ fun e _ => hi e]
  refine (sum_le_card_nsmul _ _ _ fun e _ => le_of_eq ?_).trans_eq (nsmul_eq_mul _ _)
  have hT := (NonGaussian.Threshold.state_of_free hν).stationary (t • e)
  conv_rhs => rw [← hT.map_eq]
  exact (integral_map hT.measurable.aemeasurable hX.1.abs.aestronglyMeasurable).symm

include hν in
theorem wall_mean (hX : IsBoundedObservable X) (r : ℕ) :
    ∫ σ, |fromWall r X σ| ∂ν.toMeasure ≤ ∫ σ, |X σ| ∂ν.toMeasure := by
  have hY : IsBoundedObservable fun σ => |X σ| := by
    obtain ⟨M,hM⟩ := hX.2
    exact ⟨hX.1.abs,M,fun σ => by rw [abs_abs]; exact hM σ⟩
  have h := StatisticalMechanics.integral_update_of_gibbs (StatisticalMechanics.free_isGibbs hν)
    (box (r-1)) (hY.integrable ν)
  refine (integral_mono ((hX.gibbsAverage (box (r-1))).integrable ν).abs
    ((hY.gibbsAverage (box (r-1))).integrable ν) fun _ => abs_integral_le_integral_abs).trans_eq h.symm

include hν in
theorem move_mean (hX : IsBoundedObservable X) (hY : IsBoundedObservable Y) (t m r : ℕ) :
    ∫ σ, |fromWall r (gather t m X) σ-fromWall r (gather t m Y) σ| ∂ν.toMeasure ≤
      (box m).card*∫ σ, |X σ-Y σ| ∂ν.toMeasure := by
  have he : fromWall r (gather t m (fun σ => X σ-Y σ)) =
      fun σ => fromWall r (gather t m X) σ-fromWall r (gather t m Y) σ := by
    have hg : gather t m (fun σ => X σ-Y σ) = fun σ => gather t m X σ-gather t m Y σ := by
      funext σ
      simp only [gather,sum_sub_distrib]
    rw [hg]
    funext σ
    exact integral_sub ((gather_bounded _ _ hX).integrable _) ((gather_bounded _ _ hY).integrable _)
  have h := wall_mean hν (gather_bounded t m (hX.sub hY)) r
  change (∫ σ, |fromWall r (gather t m (fun σ => X σ-Y σ)) σ| ∂ν.toMeasure) ≤ _ at h
  rw [he] at h
  exact h.trans (gather_mean hν (hX.sub hY) t m)

variable {E : Type*} [NormedAddCommGroup E] {U : E → Ω → ℝ} {P : (Ω → ℝ) → E}
    {i : ℕ} {B : ℝ}

include hν in
theorem Charge.step (hB : 0 < B) (h : Charge ν i B U P) (hU : ∀ a, IsBoundedObservable (U a))
    (hX : IsBoundedObservable X) (hx : DependsOn X (box i : Set Site)) (hY : IsBoundedObservable Y)
    (hy : DependsOn Y (box i : Set Site)) (t m r : ℕ) :
    ∫ σ, |descend m t r U (P X) X σ-descend m t r U (P Y) Y σ| ∂ν.toMeasure ≤
      ((box m).card*(1+B*B))*∫ σ, |X σ-Y σ| ∂ν.toMeasure := by
  refine (move_mean hν (hX.sub (hU (P X))) (hY.sub (hU (P Y))) t m r).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  let d := ∫ σ, |X σ-Y σ| ∂ν.toMeasure
  have h₁ := mul_le_mul_of_nonneg_left (h.coef hX hx hY hy) hB.le
  have h₂ (σ : Ω) : |(X σ-U (P X) σ)-(Y σ-U (P Y) σ)| ≤ |X σ-Y σ|+B*(B*d) := by
    rw [sub_sub_sub_comm]
    exact (abs_sub _ _).trans (add_le_add le_rfl ((h.low _ _ _).trans h₁))
  have hI := (hX.sub (hU (P X))).sub (hY.sub (hU (P Y)))
  refine (integral_mono (hI.integrable ν).abs
    (((hX.sub hY).integrable ν).abs.add (integrable_const (B*(B*d)))) h₂).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_add ((hX.sub hY).integrable ν).abs (integrable_const _),
    integral_const,probReal_univ,one_smul]
  change d+B*(B*d) = (1+B*B)*d
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Source
