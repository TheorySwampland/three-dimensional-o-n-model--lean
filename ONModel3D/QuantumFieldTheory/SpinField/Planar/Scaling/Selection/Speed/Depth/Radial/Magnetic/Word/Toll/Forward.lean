module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Toll.Mass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Forward

/-! A bounded test on any private output contracts through the true one-step update. The error is measured before normalization on null outcomes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Toll

open Critical Reference Finset PowerSeries WordJet
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Magnetic.Word.Random (Kernel)
open Magnetic.Word.Latent (add triple outcome density stage Consistent outcome_nonneg)
open Magnetic.Word.Probe (Reads)
open Magnetic.Word.Trace (Post Near Path Support advance)
open scoped Classical

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J] [MeasurableSpace A]
    {m B j n : ℕ} {K : Channel (width m) A} {S T : Finset Site} {i : ℤ}
    {F : Kernel (↥S → A) I} {G : Kernel (↥T → A) J}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Reference.Expansion ℕ A X} {s k p : ℕ} {x : X}
    {q : Letters A} {M ε : ℝ}

open Magnetic.Word.Latent (average average_bound)

omit [MeasurableSpace A] in
theorem test_coeff (F : Kernel (↥S → A) I) (g : I → ℝ) :
    (∑ a, g a * coeff k (evaluate U s i x F a)) =
      ∑ y, average F g y * U i S y s k (fun _ => x) := by
  simp only [evaluate_eq,average,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

omit [MeasurableSpace A] in
theorem average_advance (K : Channel (width m) A) (F : Kernel (↥S → A) I)
    (g : I → ℝ) (y : ↥(K.support S) → A) :
    average (advance K F) g y = ∑ z, (K.block S y).mass z * average F g z := by
  simp only [advance,average,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

theorem outcome_advance [MeasurableSingletonClass A] (K : Channel (width m) A)
    (q : Letters A) (F : Kernel (↥S → A) I) :
    outcome q (advance K F) = outcome (K.push q) F := by
  funext a
  simp only [outcome,advance,K.update,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

omit [MeasurableSpace A] in
theorem variation {N : ℕ} (hS : S ⊆ box N)
    (hv : Survey.Advances K (U i) (U (i+1)) s x k N ε)
    (F : Kernel (↥S → A) I) :
    ∑ y, |coeff k (evaluate U s i x (advance K F) y) -
      coeff k (evaluate U s (i+1) x F y)| ≤ ε := by
  let e y := coeff k (evaluate U s i x (advance K F) y) - coeff k (evaluate U s (i+1) x F y)
  let g y := if 0 ≤ e y then (1:ℝ) else -1
  have he (y) : |e y| = g y * e y := by
    unfold g
    split
    · next h => rw [abs_of_nonneg h,one_mul]
    · next h => rw [abs_of_neg (lt_of_not_ge h),neg_one_mul]
  have hh := hv k le_rfl S hS (average F g) (average_bound F (fun y => by unfold g; split <;> simp))
  change ∑ y, |e y| ≤ ε
  simp_rw [he]
  simp only [e,mul_sub,sum_sub_distrib,test_coeff,average_advance]
  exact (le_abs_self _).trans hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Toll
end
