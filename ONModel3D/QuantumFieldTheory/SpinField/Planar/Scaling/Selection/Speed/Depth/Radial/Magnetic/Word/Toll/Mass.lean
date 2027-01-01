module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Toll.Moment

/-! Recover scalar coefficient moments from the full weighted truncated norm and conversely. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Toll

open Critical Reference Finset
open Stress.Fixed.Construction.Mesh.Root
open Block (width)
open Meet.Reading (project)
open Magnetic.Word.Cluster (Cell)
open Magnetic.Word.Random (Kernel)
open Magnetic.Word.Latent (add triple outcome density)
open Magnetic.Word.Track (report Sides)
open scoped Classical

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J] {m h B j n : ℕ}
    {K : Channel (width m) A} {S T : Finset Site} {a : Cell} {i : ℤ}
    {F : Kernel (↥S → A) I} {G : Kernel (↥T → A) J}

open PowerSeries WordJet
open Magnetic.Word.Trace (Post Near Path Support)
open Magnetic.Word.Profile (test unitSeries base)
open Magnetic.Word.Latent (Consistent)
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Reference.Expansion ℕ A X} {s k p : ℕ} {x : X}

open Magnetic.Word.Probe (Reads)
open Magnetic.Word.Latent (value outcome_nonneg)
variable [MeasurableSpace A] {q : Letters A} {M ε : ℝ}

open Magnetic.Word.Survey (sparseCost)
variable [MeasurableSingletonClass A]

theorem total (q : Letters A) (F : Kernel (↥S → A) I) : ∑ y, outcome q F y = 1 := by
  unfold outcome
  rw [sum_comm]
  simp only [← mul_sum,F.one,mul_one,Meet.Reading.total]

theorem start (q : Letters A) (F : Kernel (↥S → A) I)
    (U : ℤ → Reference.Expansion ℕ A X) (s : ℕ) (i : ℤ) (x : X) (p : ℕ) :
    moment q F U s i x 0 p = 1 := by
  simp only [moment,density,Profile.unit_zero (Profile.test_graded U s i _),abs_one,
    one_pow,mul_one,total]

omit [MeasurableSingletonClass A] in
theorem upper (hu : Reads (entries q S) U s i)
    (he : sparseCost F.mass U s i x k p ≤ M) :
    moment q F U s i x k p ≤ M := by
  refine le_trans ?_ (Latent.size hu he)
  refine sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (outcome_nonneg ..)
  apply pow_le_pow_left₀ (abs_nonneg _)
  simpa only [testNorm,radius_C,realNorm_eq,abs_one,one_pow,mul_one] using
    coeff_le_radius realNorm k 1 (le_refl k) (density F U s i x y)

theorem aggregate (hu : Reads (entries q S) U s i) (hM : 1 ≤ M)
    (he : ∀ k' ≤ k, moment q F U s i x k' p ≤ M) :
    sparseCost F.mass U s i x k p ≤ (k+2:ℝ)^(p+1) * M := by
  have ht := Probe.moment (fun y => outcome_nonneg q F y) ((total q F).trans_le hM)
    (density F U s i x) he
  unfold sparseCost
  simp_rw [value hu F]
  exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Toll
end
