module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Derivative.Offset

/-! Transfer the one-site projection of a bounded finite word between two locally close letter laws. -/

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

variable {hp : ∀ S x, 0 < entries p S x} {hq : ∀ S x, 0 < entries q S x}
    {S : Finset Site} {f : (↥S → A) → ℝ}

theorem change_norm (h : Near (table p hp S) (table q hq S) (ε^2))
    (hε : 0 ≤ ε) (hB : 0 ≤ B) (hf : ∀ x, |f x| ≤ B) :
    ‖(Hilbert.tests q).expand S f‖ ≤ ‖(Hilbert.tests p).expand S f‖ + B*ε := by
  have hh := h.symm (f := fun x => f x ^ 2) (sq_nonneg B) (fun x => by
    rw [abs_of_nonneg (sq_nonneg _),← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hf x) 2)
  have hu : ‖(Hilbert.tests q).expand S f‖^2 - ‖(Hilbert.tests p).expand S f‖^2 ≤ B^2*ε^2 := by
    rw [show ‖(Hilbert.tests q).expand S f‖^2 = ∑ x, entries q S x * f x ^ 2 from
          (Hilbert.sample q hq).norm_expand S f,
        show ‖(Hilbert.tests p).expand S f‖^2 = ∑ x, entries p S x * f x ^ 2 from
          (Hilbert.sample p hp).norm_expand S f]
    exact (abs_le.mp hh).2
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [add_sq,mul_pow]
  linarith only [hu,mul_nonneg (norm_nonneg ((Hilbert.tests p).expand S f)) (mul_nonneg hB hε)]

theorem change_difference [Nonempty A] (hκ : 0 < κ) (hl : Lower p κ) (hl' : Lower q κ)
    (h : Near (table p hp S) (table q hq S) (ε^2))
    (hε : 0 ≤ ε) (hB : 0 ≤ B) (hf : ∀ x, |f x| ≤ B) :
    ‖difference q 0 ((Hilbert.tests q).expand S f)‖ ≤
      2*((1+(Real.sqrt κ)⁻¹)*‖difference p 0 ((Hilbert.tests p).expand S f)‖ + 2*B*ε) := by
  let a := Classical.arbitrary A
  have hu (x) : |offset a S f x| ≤ 2*B :=
    (abs_sub _ _).trans ((add_le_add (hf _) (hf _)).trans_eq (two_mul B).symm)
  have hc := change_norm h hε (by positivity) hu
  rw [offset_expand hκ hl] at hc
  rw [← offset_difference hκ hl' a]
  exact (difference_bound _ _).trans (mul_le_mul_of_nonneg_left
    (hc.trans (add_le_add (offset_bound hκ hl a _) le_rfl)) zero_le_two)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Derivative
end
