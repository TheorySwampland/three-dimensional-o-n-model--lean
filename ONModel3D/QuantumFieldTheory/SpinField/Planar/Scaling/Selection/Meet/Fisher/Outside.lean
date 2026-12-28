module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Fisher.Loss
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Erase.Protected
import Mathlib.Tactic.Positivity

/-! A norm-preserving input has an output measurable outside
every fixed box. The erasure expense is paid before passing to the
outer limit, so no quantitative convergence rate is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Fisher

open UniqueCFT.Report Reading Reference Erase Finset Filter
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : Reading.Tests A E} {q p : Letters A} {b : ℕ} {K : Channel b A}
    (Q : Sample B q) (hk : K.push q = p) (r : Law A)
    (S D : Finset Site) (f : E) {κ : ℝ}

def exterior (K : Channel b A) (S D : Finset Site) (f : E) :=
  fresh r (protectedSites S D) (fun y => Reverse.average K q S Q y f)

include hk in
theorem exterior_bound (hκ : 0 < κ) (hu : κ ≤ 1) (hf : Floor K κ) :
    ‖Reverse.stage Q K p S f - (Hilbert.tests p).expand S (exterior Q r K S D f)‖^2 ≤
      (2 + 2 * (κ ^ D.card)⁻¹) * (‖Q.embed f‖^2 - ‖Reverse.stage Q K p S f‖^2) := by
  let g := fun y => Reverse.average K q S Q y f
  let z := fun y => (g y - exterior Q r K S D f y)^2
  have he : ‖Reverse.stage Q K p S f - (Hilbert.tests p).expand S (exterior Q r K S D f)‖^2 =
      ∑ y, entries p S y * z y := by
    rw [Reverse.stage,Reverse.box_apply,Tests.expand_sub]
    exact (Hilbert.sample p (Reverse.positive hk)).norm_expand S _
  have hx : ∑ y, entries p S y * z y =
      ∑ x, entries q (K.support S) x * (K.block S x).mean z := by
    rw [← hk]
    simp only [K.update,Law.mean,sum_mul,mul_sum,mul_assoc]
    rw [sum_comm]
  rw [he,hx]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (loss Q hk S f) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ MeasureTheory.measureReal_nonneg
  exact erase_bound (fun i => K.rule (x ∘ K.address i)) r _ g hκ hu (fun _ => hf _)
    (protected_card S D) _

theorem exterior_limit (h : ‖Reverse.posterior Q hk f‖ = ‖Q.embed f‖) :
    Tendsto (fun n => (Hilbert.tests p).expand (cubes.box n)
      (exterior Q r K (cubes.box n) D f)) atTop (𝓝 (Reverse.posterior Q hk f)) := by
  obtain ⟨κ,hκ,hu,hf⟩ := floor K
  have ht := Reverse.convergence Q hk f
  have hz := ((tendsto_const_nhds (x := ‖Q.embed f‖^2)).sub (ht.norm.pow 2)).const_mul
    (2 + 2 * (κ ^ D.card)⁻¹)
  rw [h,sub_self,mul_zero] at hz
  have hv := squeeze_zero (fun _ => sq_nonneg _) (fun n =>
    exterior_bound Q hk r (cubes.box n) D f hκ hu.le hf) hz
  have he := hv.sqrt
  simp only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] at he
  simpa only [sub_sub_cancel,sub_zero] using ht.sub (tendsto_zero_iff_norm_tendsto_zero.mpr he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Fisher
