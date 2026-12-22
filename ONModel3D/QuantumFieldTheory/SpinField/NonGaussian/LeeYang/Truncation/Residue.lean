module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Pole.Result
public import ONModel3D.StatisticalMechanics.LeeYang.Closed

/-! The positive residues of a directional insertion control the entire quotient off the real axis, even when its constant coefficient vanishes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Truncation

open Polynomial Filter Set
open scoped Topology
open Complex (I)
open StatisticalMechanics.LeeYang
open Pole (Resolves blade)
variable {p q u : ℝ[X]} {d n k : ℕ} {s t r R A B : ℝ} {z : ℂ}

def read (p : ℝ[X]) (z : ℂ) : ℂ := aeval z p

theorem nonreal (hs : p.Splits) (hp : p ≠ 0) (hz : z.im ≠ 0) : read p z ≠ 0 :=
  fun h => hz ((splits_iff_complex_roots hp).mp hs z h)

theorem sub_ne (hz : z.im ≠ 0) (a : ℝ) : z - (a:ℂ) ≠ 0 :=
  sub_ne_zero.mpr fun he => hz (by rw [he,Complex.ofReal_im])

theorem fraction (hp : read p z ≠ 0) (hz : z.im ≠ 0) {w : ℝ → ℝ}
    (he : q = ∑ a ∈ p.roots.toFinset, C (w a) * blade p a) :
    read q z / read p z = ∑ a ∈ p.roots.toFinset, (w a:ℂ) / (z-a) := by
  rw [div_eq_iff hp,he,read,map_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hi := congrArg (aeval z) (Pole.mul_blade (isRoot_of_mem_roots
    (Multiset.mem_toFinset.mp ha)))
  simp only [map_mul,map_sub,aeval_X,aeval_C,
    Complex.coe_algebraMap] at hi ⊢
  rw [read,← hi,← mul_assoc,div_mul_cancel₀ _ (sub_ne hz a)]

theorem imaginary (hs : p.Splits) (hp : p ≠ 0) {w : ℝ → ℝ}
    (he : q = ∑ a ∈ p.roots.toFinset, C (w a) * blade p a) (hz : z.im ≠ 0) :
    (read q z / read p z).im =
      -(z.im * ∑ a ∈ p.roots.toFinset, w a / Complex.normSq (z-a)) := by
  rw [fraction (nonreal hs hp hz) hz he,Complex.im_sum,Finset.mul_sum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Complex.div_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,Complex.sub_im,
    sub_zero]
  ring

theorem splits_next (hs : p.Splits) (hp : p ≠ 0) (h : Resolves p q) (hq : q ≠ 0) : q.Splits := by
  obtain ⟨w,hw,he⟩ := h
  refine (splits_iff_complex_roots hq).mpr fun z hz => ?_
  by_contra hn
  have hi := imaginary hs hp he hn
  change read q z = 0 at hz
  rw [hz,zero_div,Complex.zero_im,eq_comm,neg_eq_zero,mul_eq_zero] at hi
  have hw0 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun a ha => div_nonneg (hw a ha) (Complex.normSq_nonneg (z-a)))).mp (hi.resolve_left hn)
  apply hq
  rw [he]
  refine Finset.sum_eq_zero fun a ha => ?_
  have hh := (div_eq_zero_iff.mp (hw0 a ha)).resolve_right
    (Complex.normSq_pos.mpr (sub_ne hn a)).ne'
  rw [hh,map_zero,zero_mul]

theorem normalizer (hs : p.Splits) (hp : p ≠ 0) {w : ℝ → ℝ}
    (he : q = ∑ a ∈ p.roots.toFinset, C (w a) * blade p a) :
    (∑ a ∈ p.roots.toFinset, w a / ‖I-a‖^2) ≤ ‖read q I / read p I‖ := by
  have hi := imaginary (z := I) hs hp he (by simp)
  simp only [Complex.I_im,one_mul,Complex.normSq_eq_norm_sq] at hi
  exact le_trans (le_abs_self _) (by rw [← abs_neg,← hi]; exact Complex.abs_im_le_norm _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Truncation
end
