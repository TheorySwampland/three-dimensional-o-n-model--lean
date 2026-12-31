module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Specialize

/-! The scalar identities needed to sample a finite sum of analytic table entries. They hold for ordinary evaluation and for stationary jets. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark

open Letter.Period Letter.Period.Magnetic Germ Slot Filter
open scoped Topology

/-- Evaluate a scalar germ, retaining constants, finite sums and products. -/
structure Trace (ι J : Type) [Fintype ι] [CommRing J] [Algebra ℝ J] where
  take : ((ι → ℝ) → ℝ) → J
  fixed : ∀ c, take (fun _ => c) = algebraMap ℝ J c
  congr : ∀ {f g : (ι → ℝ) → ℝ}, f =ᶠ[𝓝 (0 : ι → ℝ)] g → take f = take g
  mul : ∀ {f g : (ι → ℝ) → ℝ}, AnalyticAt ℝ f 0 → AnalyticAt ℝ g 0 →
    take (fun z => f z * g z) = take f * take g
  sum : ∀ {A : Type} [Fintype A] {f : A → (ι → ℝ) → ℝ}, (∀ i, AnalyticAt ℝ (f i) 0) →
    take (fun z => ∑ i, f i z) = ∑ i, take (f i)

namespace Trace

variable {ι J A : Type} [Fintype ι] [CommRing J] [Algebra ℝ J] [Fintype A]

def base : Trace Empty ℝ where
  take f := f 0
  fixed _ := rfl
  congr h := h.eq_of_nhds
  mul _ _ := rfl
  sum _ := rfl

theorem scalar_one {R : Type} [CommRing R] [Algebra ℝ R] (c : ℝ) :
    c • (1 : R) = algebraMap ℝ R c := by rw [Algebra.smul_def,mul_one]

def jet [DecidableEq ι] (D : ι → MvPowerSeries ι ℝ) (M : ℕ) :
    Trace ι (Separated.Quotient D M) where
  take := sample D M
  fixed c := (sample_const D M c).trans (scalar_one (R := Separated.Quotient D M) c)
  congr h := Grid.congr D M h
  mul hf hg := sample_mul D M hf hg
  sum hf := sample_sum D M hf

theorem const_mul (t : Trace ι J) (c : ℝ) {f : (ι → ℝ) → ℝ}
    (hf : AnalyticAt ℝ f 0) :
    t.take (fun z => c * f z) = algebraMap ℝ J c * t.take f := by
  rw [t.mul (show AnalyticAt ℝ (fun _ : ι → ℝ => c) 0 from analyticAt_const) hf,t.fixed]

theorem weighted (t : Trace ι J) (c : A → ℝ) {f : A → (ι → ℝ) → ℝ}
    (hf : ∀ i, AnalyticAt ℝ (f i) 0) :
    t.take (fun z => ∑ i, c i * f i z) = ∑ i, algebraMap ℝ J (c i) * t.take (f i) := by
  rw [t.sum (f := fun i z => c i * f i z) (fun i => analyticAt_const.mul (hf i))]
  exact Finset.sum_congr rfl fun i _ => t.const_mul _ (hf i)

end Trace

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark
end
