module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Column.Estimate

/-! Average the same-sign triangle over the whole cell. The
susceptibility, rather than an axial value, remains in the denominator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative

open MeasureTheory Encounter NearLeg Threshold
open Charge.Tail (radius radius_sub radius_le)
open Dipole.Label (Far)

open Weak StatisticalMechanics.PhaseDiagram.XY
open Bridge.Arm (labels_cons labels_nil legSum_nil legSum_cons)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {ρ Z a : ℝ} {i k : ℕ}
  {x t o z w : Site} {J : State} {A : Finset Site}

theorem triangle (J : State) (x w t z : Site) :
    J.visit x w t * J.pair x z ≤
      J.visit x w z * J.pair x t + J.visit x t z * J.pair x w := by
  have h := J.leg (evaluation x ^ 2 / (evaluation w * evaluation t))
    (evaluation x / evaluation z) z [x] [t,w] (by
      simp only [labels_cons,labels_nil,mul_one,sq]
      apply Additive.ofMul.injective
      simp only [ofMul_div,ofMul_mul]
      abel)
  rw [legSum_cons,legSum_cons,legSum_nil,add_zero] at h
  refine h.trans_eq ?_
  unfold State.visit State.pair
  congr 3 <;> apply Additive.ofMul.injective <;>
    simp only [ofMul_div,ofMul_mul] <;> abel

def charge (J : State) (w : Site) (a M : ℝ) (B : Finset Site) (x : Site) :=
  (∑ z ∈ B, a * J.visit x w z) + a * J.pair x w * M

theorem charge_nonneg (J : State) (w : Site) (ha : 0 ≤ a) {M : ℝ} (hm : 0 ≤ M)
    (B : Finset Site) (x : Site) : 0 ≤ charge J w a M B x :=
  add_nonneg (Finset.sum_nonneg fun _ _ => mul_nonneg ha (J.nonneg _))
    (mul_nonneg (mul_nonneg ha (J.nonneg _)) hm)

theorem average (hν : IsFreeBoundaryState betaChi ν) (hc : Column ν ρ k Z)
    (h : Interior ν J A) (hb : block o i ⊆ A) (hx : x ∈ block o i)
    (ha : 0 ≤ a) (w : Site) (ht : (2:ℝ)^(i-k) ≤ dist t x)
    (hp : J.pair x t ≤ twoPoint ν (x-t))
    (hv : ∀ z ∈ block o i, J.visit x t z ≤ Bridge.fourPoint ν x x t z) :
    a * J.visit x w t ≤
      1024 * Z * (boxDensity ν (radius (t-x)) / boxSum ν (2^i)) *
        charge J w a (duration ν ρ i) (block o i) x := by
  obtain ⟨he,hu⟩ := hc hx ht hp hv
  let B := block o i
  have hl : boxSum ν (2^i) ≤ 1024 * ∑ z ∈ B, J.pair x z := by
    have hg := Finset.sum_le_sum (s := B) fun z hz => h.lower x (hb hx) z (hb hz)
    rw [← Finset.sum_div] at hg
    unfold B at hg ⊢
    unfold block at hx hg ⊢
    linarith only [hg,row_lower hν hx]
  have ht' := Finset.sum_le_sum (s := B) fun z _ => triangle J x w t z
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul] at ht'
  have he' := mul_le_mul_of_nonneg_left he
    (Finset.sum_nonneg (s := B) (fun z _ => show 0 ≤ J.visit x w z from J.nonneg _))
  have hu' := mul_le_mul_of_nonneg_right hu (show 0 ≤ J.pair x w from J.nonneg _)
  have hs := ht'.trans (add_le_add he' hu')
  rw [charge,← Finset.mul_sum]
  have hm : 0 ≤ J.visit x w t := J.nonneg _
  apply le_of_mul_le_mul_right _ (boxSum_pos hν (2^i))
  field_simp [show 0 < boxSum ν (2^i) from boxSum_pos hν _]
  unfold B at *
  linarith only [mul_le_mul_of_nonneg_left hl (mul_nonneg ha hm),
    mul_le_mul_of_nonneg_left hs ha]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative
end
