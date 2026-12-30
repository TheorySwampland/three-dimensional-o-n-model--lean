module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Outer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Charge

/-! The difference of the two placements of an insertion, summed over a
finite family of words, is bounded by the reading of the insertion alone
and by the size of the family. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram XY
open Critical Stress Stress.Fixed Detect
open Heat (cosine mark)
open Heat.Angle
open NonGaussian.Bridge.Arm (readCharge)
open QFTInfra.Foundation

variable {β b h N : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {p r x y : Charge Site}
    {J : Type} [Fintype J] {s : J → Charge Site} {P : J → J → ℝ}

/-- Both readings of a word, without and with the insertion. -/
structure Sized (m : Observable → ℝ) (r : Charge Site) (b A h : ℝ) (x : Charge Site) : Prop where
  plain : |m (cosine x)| ≤ A
  inserted : |m fun σ => cosine x σ * (cosine r σ - b)| ≤ A * h

theorem outer_nonneg (hν : Row β ν) (hp : 0 < readCharge ν p) (r : Charge Site) :
    0 ≤ outer ν p (cosine r) := by
  have h := free_centered 0 (coupling_pos β).le zero_le_one p r (fun _ : Fin 0 => 1) (fun _ => 0) 0
  simp only [← hν.state,one_mul,mul_zero,zero_mul,add_zero,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_pow] at h
  have hm : mark (readCharge ν) p r / readCharge ν p = outer ν p (cosine r) := by
    rw [← outer_response,response,mark,pair]
    field_simp
  rw [hm] at h
  linarith only [h]

private theorem placement_le {A : ℝ} (hA : 0 ≤ A)
    (hx : Sized (fun X => ∫ σ, X σ ∂ν.toMeasure) r b A h x)
    (hy : Sized (outer ν p) r b (N*A) h y) :
    |placement (readCharge ν) p r b x y| ≤ 2 * (h * N * A^2) := by
  rw [outer_placement]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul]
  have h₁ := mul_le_mul hx.plain hy.inserted (abs_nonneg _) hA
  have h₂ := mul_le_mul hx.inserted hy.plain (abs_nonneg _) ((abs_nonneg _).trans hx.inserted)
  linarith only [h₁,h₂]

theorem placement_sum (hν : Row β ν) (hp : 0 < readCharge ν p)
    (hP : ∀ i j, 0 ≤ P i j)
    (hE : ∀ i j x, x = s i / s j ∨ x = s i * s j →
      Sized (fun X => ∫ σ, X σ ∂ν.toMeasure) r b (P i j) h x)
    (hl : ∀ i j x, x = s i / s j ∨ x = s i * s j → Sized (outer ν p) r b (N * P i j) h x) :
    (∑ i, |placement (readCharge ν) p r b (s i) (s i)|)^2 ≤
      2 * outer ν p (cosine r) * (h * N * ∑ i, ∑ j, P i j ^ 2) := by
  let c (i : J) : ℝ := SignType.sign (placement (readCharge ν) p r b (s i) (s i))
  have hc (i) : |c i| ≤ 1 := by
    unfold c
    rcases SignType.sign (placement (readCharge ν) p r b (s i) (s i)) with _ | _ | _ <;> simp
  have he : linear (readCharge ν) p r b s c =
      ∑ i, |placement (readCharge ν) p r b (s i) (s i)| :=
    Finset.sum_congr rfl fun i _ => sign_mul_self _
  have hq := angle_square hν p r b hp s c
  rw [he] at hq
  have hr := outer_nonneg hν hp r
  have hs : square (readCharge ν) p r b s c ≤ 4 * (h * N * ∑ i, ∑ j, P i j ^ 2) := by
    calc
      _ ≤ ∑ i, ∑ j, 4 * (h * N * P i j ^ 2) := by
        unfold square
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        have h₁ := placement_le (hP i j) (hE i j _ (.inl rfl)) (hl i j _ (.inr rfl))
        have h₂ := placement_le (hP i j) (hE i j _ (.inr rfl)) (hl i j _ (.inl rfl))
        refine (le_abs_self _).trans ?_
        rw [← mul_assoc,abs_mul,abs_mul]
        have hd := (abs_add_le _ _).trans (add_le_add h₁ h₂)
        refine (mul_le_of_le_one_left (abs_nonneg _)
          ((mul_le_of_le_one_left (abs_nonneg _) (hc i)).trans (hc j))).trans (hd.trans_eq ?_)
        ring
      _ = _ := by simp only [← Finset.mul_sum]
  refine hq.trans ((mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq ?_)
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid
end
