module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Posterior.Dual

/-! A local rule on nested test boxes comes with a size estimate and a stronger bound for enlarging the outer box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential

namespace Posterior

open MeasureTheory Filter Finset NonGaussian Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Update (Layers posterior)
open Actual.Update.Dual (Priced reading reading_apply)
open Actual.Update.Ring (Step input span)
open Actual.Reverse (Row Test normAt lift)
open Chain.Scale.Report.Gain.Carrier (Decays)
open Meet.Reading (Hilbert)
open Real (exp)
open scoped Classical ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m d k n M N : ℕ} {K : Channel (width m) A} {p q : Letters A}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {η δ C D ρ : ℝ}

set_option maxHeartbeats 750000


abbrev Rule (A : Type) := ∀ n N, PLift (n ≤ N) → Test A n → Test A N

def restrict (A : Type) (U : Rule A) {n M N : ℕ} (h : n ≤ M) (hs : M ≤ N) (f : Test A n) :=
  U n N ⟨h.trans hs⟩ f - lift hs (U n M ⟨h⟩ f)

structure Paid (p q : Letters A) (k r a P : ℕ) (c B : ℝ) (U : Rule A) : Prop where
  size : ∀ {n N : ℕ} (h : n ≤ N) (f : Test A n),
    normAt q k (U n N ⟨h⟩ f) ≤ B*(1+n)^a*normAt p r f
  tail : ∀ {n M N : ℕ} (h : n ≤ M) (hs : M ≤ N),
    P*(1+n) ≤ M → ∀ f : Test A n,
      normAt q k (restrict A U h hs f) ≤ B*exp (-(c*M))*normAt p r f

variable {r a P : ℕ} {U W : Rule A}

namespace Paid

theorem mono (h : Paid p q k r a P δ C U) {r' a' P' : ℕ} (hr : r ≤ r') (ha : a ≤ a')
    (hP : P ≤ P') (hδ : ρ ≤ δ) (hC : 0 < C) (hD : C ≤ D) :
    Paid p q k r' a' P' ρ D U := by
  have hD' := hC.trans_le hD
  constructor
  · intro n N hn f
    exact (h.size hn f).trans (mul_le_mul (mul_le_mul hD
      (pow_le_pow_right₀ (le_add_of_nonneg_right (Nat.cast_nonneg _)) ha)
      (by positivity) hD'.le) (Reverse.normAt_mono _ hr _) (Reverse.normAt_nonneg ..)
      (by positivity))
  intro n M N hn hs hm f
  exact (h.tail hn hs ((Nat.mul_le_mul_right _ hP).trans hm) f).trans
    (mul_le_mul (mul_le_mul hD
      (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg M))))
      (Real.exp_pos _).le hD'.le) (Reverse.normAt_mono _ hr _) (Reverse.normAt_nonneg ..)
      (by positivity))

theorem norm_add (p : Letters A) (hk : 0 < k) (f g : Test A n) :
    normAt p k (f+g) ≤ normAt p k f + normAt p k g := by
  have : Fact (1 ≤ (k:ℝ≥0∞)) := ⟨by exact_mod_cast hk⟩
  simp only [← test_norm,map_add]
  exact norm_add_le _ _

theorem add (h : Paid p q k r a P δ C U) (g : Paid p q k r a P δ D W) (hk : 0 < k) :
    Paid p q k r a P δ (C+D) (U+W) := by
  constructor
  · intro n N hn f
    rw [add_mul,add_mul]
    exact (norm_add q hk _ _).trans (add_le_add (h.size hn f) (g.size hn f))
  intro n M N hn hs hm f
  have he : restrict A (U+W) hn hs f = restrict A U hn hs f + restrict A W hn hs f := by
    simp only [restrict,Pi.add_apply,map_add]
    abel
  rw [he,add_mul,add_mul]
  exact (norm_add q hk _ _).trans (add_le_add (h.tail hn hs hm f) (g.tail hn hs hm f))

theorem scale (h : Paid p q k r a P δ C U) (hk : 0 < k) (t : ℝ) :
    Paid p q k r a P δ (|t| * C) (t • U) := by
  constructor
  · intro n N hn f
    simp only [Pi.smul_apply,norm_scale q hk,mul_assoc]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (h.size hn f) (abs_nonneg t)
  intro n M N hn hs hm f
  have he : restrict A (t • U) hn hs f = t • restrict A U hn hs f := by
    simp only [restrict,Pi.smul_apply,map_smul,smul_sub]
  rw [he,norm_scale q hk]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (h.tail hn hs hm f) (abs_nonneg t)

end Paid

end Posterior

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
end
