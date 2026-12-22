module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Outward.Interpolation

/-! The separated boxes give an eightfold drop in the cross two-point
function. In the six-point inequality this pays for the two vacuum
terms before interpolation, retaining only one three-point error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Outward

open MeasureTheory Bridge Threshold
open StatisticalMechanics (free_unique)
open ResidencePower (near far shell cross_magnetic second fourPoint_kernel six_point_lower)
open Dipole (mixed)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {B R : ℕ}
    {d c A t a : ℝ} {x y b : Site}

theorem four_nonneg (hν : IsFreeBoundaryState betaChi ν) (u v x y : Site) :
    0 ≤ fourPoint ν u v x y := by
  rw [free_unique hν free_at_chi]
  exact fourPoint_nonneg betaChi_pos.le _ _ _ _

theorem exchange (hν : IsFreeBoundaryState betaChi ν)
    (hd : 0 < d) (ha : 0 < a) (ht : 0 < t) (hA : 0 < A)
    (hg : d * a ≤ twoPoint ν (y-x)) (hp : d * a ≤ twoPoint ν b)
    (hdrop : 8 * twoPoint ν (y-x) ≤ twoPoint ν x) (hclose : twoPoint ν b ≤ twoPoint ν (b-y))
    (hk : c * t^2 ≤ Charge.kernel ν (y-x)) (hh : fourPoint ν y y x b ≤ A * a * t) :
    c/2 * t^2 ≤ second ν b x y / 2 +
      (A/d^2 * (t/a)) * fourPoint ν y 0 x x := by
  have h₁ := twoPoint_pos hν (y-x)
  have h₂ := twoPoint_pos hν b
  have h₃ := Charge.kernel_nonneg hν (y-x)
  have h₄ := four_nonneg hν y 0 x x
  have h₅ := four_nonneg hν y y x b
  have hu := mul_le_mul_of_nonneg_left (mul_le_mul hdrop hclose h₂.le
    (twoPoint_nonneg hν x)) h₃
  have hs := six_point_lower hν b x y
  have he : fourPoint ν y 0 x x * fourPoint ν y y x b ≤
      twoPoint ν (y-x) * twoPoint ν b * ((A/d^2 * (t/a)) * fourPoint ν y 0 x x) := by
    calc
      _ ≤ fourPoint ν y 0 x x * (A*a*t) := mul_le_mul_of_nonneg_left hh h₄
      _ = d*a * (d*a) * ((A/d^2 * (t/a)) * fourPoint ν y 0 x x) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul hg hp (by positivity) h₁.le)
        (by positivity)
  apply le_of_mul_le_mul_left _ (mul_pos h₁ h₂)
  have ht' := mul_le_mul_of_nonneg_left hk (mul_pos h₁ h₂).le
  have hzero := mul_nonneg (mul_pos h₁ h₂).le h₃
  have hz := mul_nonneg h₄ h₅
  rw [second,← twoPoint_eq,fourPoint_kernel hν]
  have hcancel : twoPoint ν b * (mixed ν y x 0 b / twoPoint ν b) =
      mixed ν y x 0 b := mul_div_cancel₀ _ h₂.ne'
  linarith only [ht',hzero,hz,he,hs,hu,congrArg (twoPoint ν (y-x) * ·) hcancel]

def pairMass (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : Finset Site) :=
  ∑ u ∈ S, ∑ w ∈ S, fourPoint ν 0 0 u w

theorem mass_sum (hν : IsFreeBoundaryState betaChi ν) {E F S : Finset Site}
    (he : ∀ x ∈ E, -x ∈ S) (hf : ∀ x ∈ E, ∀ y ∈ F, y-x ∈ S) :
    ∑ x ∈ E, ∑ y ∈ F, fourPoint ν x x y 0 ≤ pairMass ν S := by
  let f : Site × Site → Site × Site := fun p => (-p.1, p.2-p.1)
  have h : (∑ p ∈ E ×ˢ F, fourPoint ν p.1 p.1 p.2 0) ≤
      ∑ q ∈ S ×ˢ S, fourPoint ν 0 0 q.1 q.2 := by
    refine Finset.sum_le_sum_of_injOn f ?_ ?_ ?_ (fun _ _ _ => four_nonneg hν ..)
    · rintro ⟨x,y⟩ _ ⟨u,v⟩ _ hp
      simp only [f,Prod.mk.injEq,neg_inj] at hp
      obtain ⟨rfl,h⟩ := hp
      exact Prod.ext rfl (sub_left_inj.mp h)
    · intro q hq
      obtain ⟨⟨x,y⟩,hp,rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨hx,hy⟩ := Finset.mem_product.mp hp
      exact Finset.mem_product.mpr ⟨he x hx,hf x hx y hy⟩
    · rintro ⟨x,y⟩ _
      simp only [f,NearLeg.Mirror.center hν x y 0,zero_sub]
      exact (fourPoint_comm_right ..).le
  simpa only [Finset.sum_product,pairMass] using h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Outward
end
