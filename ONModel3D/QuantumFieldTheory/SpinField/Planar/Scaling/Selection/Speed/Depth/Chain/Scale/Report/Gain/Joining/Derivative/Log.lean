module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Derivative.Change

/-! Moving a finite logarithm costs only the square root of the total variation multiplied by the volume loss. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Derivative

open Finset Filter MeasureTheory Reference Carrier
open Meet.Reading (Hilbert project positive)
open Meet.Restart
open Meet.Restart.Layer (translate difference difference_bound)
open Meet.Taylor (table loss loss_nonneg)
open Recovery.Letter (Word)
open Real (exp log)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p q : Letters A} {κ d D c C B ε : ℝ} {n R k : ℕ}

open Joining.Transport (Near)
open UniqueCFT.Report (Law)
open Meet (contrast)

variable {hp : ∀ S x, 0 < entries p S x} {hq : ∀ S x, 0 < entries q S x}
    {S : Finset Site}

private theorem contrast_bound {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    |contrast u v| ≤ 1 := by
  rw [contrast,abs_div,abs_of_pos (add_pos hu hv),div_le_one (add_pos hu hv)]
  simpa only [abs_of_pos hu,abs_of_pos hv] using abs_sub u v

theorem log_norm (hκ : 0 < κ) (hl : Lower p κ) (hl' : Lower q κ)
    (h : Near (table p hp S) (table q hq S) (ε^2)) (hε : 0 ≤ ε) :
    ‖(Hilbert.tests q).expand S (fun x => log (entries p S x) - log (entries q S x))‖ ≤
      loss κ S * ε := by
  let F := fun x => contrast (entries p S x) (entries q S x)
  have hb := h (f := F) zero_le_one (fun x => contrast_bound (hp S x) (hq S x))
  have hh : ∑ x, (entries p S x - entries q S x) * F x ≤ ε^2 := by
    simp only [Law.mean,table,← sum_sub_distrib,← sub_mul,one_mul] at hb
    exact (abs_le.mp hb).2
  have hL := loss_nonneg κ S
  refine le_of_sq_le_sq ?_ (by positivity)
  let g := fun x => log (entries p S x) - log (entries q S x)
  rw [mul_pow]
  refine ((Hilbert.sample q hq).norm_expand S g).le.trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (sq_nonneg _))
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  have ht : |g x| ≤ loss κ S * |F x| := by
    unfold g
    rw [← Real.log_div (hp S x).ne' (hq S x).ne']
    exact Meet.Taylor.compare hκ hl hl' S x
  have he : (entries p S x + entries q S x) * F x = entries p S x - entries q S x :=
    mul_div_cancel₀ _ (add_pos (hp S x) (hq S x)).ne'
  rw [← sq_abs (g x)]
  refine (mul_le_mul (le_add_of_nonneg_left (hp S x).le)
    (pow_le_pow_left₀ (abs_nonneg _) ht 2) (by positivity) (add_pos (hp S x) (hq S x)).le).trans_eq ?_
  rw [mul_pow,sq_abs,← he]
  ring

theorem change_whole [Nonempty A] (hκ : 0 < κ) (hl : Lower p κ) (hl' : Lower q κ)
    (h : Near (table p hp (box R)) (table q hq (box R)) (ε^2)) (hε : 0 ≤ ε)
    (hB : 0 ≤ B) {f : Word A R → ℝ} (hf : ∀ x, |f x| ≤ B) :
    ‖difference q 0 (whole q R - (Hilbert.tests q).expand (box R) f)‖ ≤
      2*((1+(Real.sqrt κ)⁻¹)*‖difference p 0 (whole p R - (Hilbert.tests p).expand (box R) f)‖ +
        2*(loss κ (box R)+B)*ε) + 2*(loss κ (box R)*ε) := by
  let g := fun x => log (entries p (box R) x)
  let G := (Hilbert.tests q).expand (box R) g
  have hu (x) : |(g-f) x| ≤ loss κ (box R)+B := by
    obtain ⟨a,b⟩ := Meet.Taylor.floor_log hκ hl (box R) x
    have hz : |g x| ≤ loss κ (box R) := by
      rw [abs_of_nonpos b,loss]
      linarith only [a]
    exact (abs_sub _ _).trans (add_le_add hz (hf _))
  have ht := change_difference hκ hl hl' h hε (add_nonneg (loss_nonneg ..) hB) hu
  rw [← (Hilbert.tests p).expand_sub,← (Hilbert.tests q).expand_sub] at ht
  have hs : ‖G - whole q R‖ ≤ loss κ (box R)*ε := by
    rw [whole,show G = (Hilbert.tests q).expand (box R) g from rfl,(Hilbert.tests q).expand_sub]
    exact log_norm hκ hl hl' h hε
  rw [show whole q R - (Hilbert.tests q).expand (box R) f =
    (G - (Hilbert.tests q).expand (box R) f) - (G - whole q R) by abel,map_sub]
  exact (norm_sub_le _ _).trans (add_le_add ht
    ((difference_bound _ _).trans (mul_le_mul_of_nonneg_left hs zero_le_two)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Derivative
end
