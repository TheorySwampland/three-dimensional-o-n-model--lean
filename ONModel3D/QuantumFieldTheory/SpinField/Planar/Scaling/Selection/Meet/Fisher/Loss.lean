module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Fisher.Erase
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Posterior
import Mathlib.Tactic.Ring

/-! If the full posterior preserves the norm, the output prediction
has vanishing remaining uncertainty under the private coins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Fisher

open UniqueCFT.Report Reading Reference Finset
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : Reading.Tests A E} {q p : Letters A} {b : ℕ} {K : Channel b A}
    (Q : Sample B q) (hk : K.push q = p) (S : Finset Site) (f : E)

include hk

theorem remaining (y : ↥S → A) :
    ∑ x, Reverse.joint K q S x y * (Q.average (K.support S) x f -
      Reverse.average K q S Q y f)^2 =
      (∑ x, Reverse.joint K q S x y * Q.average (K.support S) x f ^ 2) -
        entries p S y * Reverse.average K q S Q y f ^ 2 := by
  let t := Reverse.average K q S Q y f
  let u := fun x => Q.average (K.support S) x f
  let w := fun x => Reverse.joint K q S x y
  have he : ∑ x, w x * u x = entries p S y * t :=
    (Reverse.pair S Q hk (Hilbert.sample p (Reverse.positive hk)) y f).symm
  have ht : ∑ x, w x = entries p S y := (Reverse.coarse K q S y).trans (hk ▸ rfl)
  have h (x) : w x * (u x - t)^2 =
      w x * u x ^ 2 - 2*t*(w x * u x) + t^2*w x := by ring
  change ∑ x, w x * (u x - t)^2 = (∑ x, w x * u x ^ 2) - entries p S y * t^2
  simp_rw [h]
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,he,ht]
  ring

theorem loss :
    ∑ x, entries q (K.support S) x * (K.block S x).mean (fun y =>
      (Q.average (K.support S) x f - Reverse.average K q S Q y f)^2) ≤
      ‖Q.embed f‖^2 - ‖Reverse.stage Q K p S f‖^2 := by
  have hs : ‖Reverse.stage Q K p S f‖^2 =
      ∑ y, entries p S y * Reverse.average K q S Q y f ^ 2 := by
    rw [Reverse.stage,Reverse.box_apply]
    exact (Hilbert.sample p (Reverse.positive hk)).norm_expand S _
  rw [hs]
  simp only [Law.mean,mul_sum,← mul_assoc]
  change ∑ x, ∑ y, Reverse.joint K q S x y *
    (Q.average (K.support S) x f - Reverse.average K q S Q y f)^2 ≤ _
  rw [sum_comm]
  simp_rw [remaining Q hk S f]
  rw [sum_sub_distrib,sum_comm]
  simp_rw [← sum_mul,Reverse.fine]
  exact sub_le_sub (Q.projection_bound _ _) le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Fisher
