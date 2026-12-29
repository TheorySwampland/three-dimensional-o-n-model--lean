module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.BoxMoment

/-! Physical one-sided prediction on a moving rectangle suffices
for a normalized positive sector. The weak test may be supported on
the full exterior of the hole. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open Filter MeasureTheory Critical Uniqueness
open NonGaussian (betaChi)
open scoped Topology Classical BoundedContinuousFunction
open QFTInfra.Foundation Recovery
open Recovery.Block (Generates)
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {ι : Type*} {l : Filter ι} {j : ι → ℕ}
  {h : Realizes ν S p u Q} {D H : ι → Set Site} {W X : ι → Reading}
  {V : Set (Point 2)} {A B C : ℕ → Set Site} {δ : ℝ} {Z : ι → Reading}
open Block.Unit (Moving)
open Stress.Fixed.Gap.Report renaming Test → TestBound


variable {I : Type*} {t : ℝ} {g : Sheet h l j t I} {P : ι → Pair}

theorem Discards.of_rectangle (hQ : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hj : Tendsto j l atTop)
    (ha : Moving V (Window.mesh h) A)
    (hδ : 0 < δ) (hz : ∀ᶠ n in atTop, ∀ x ∈ A n, ∀ y ∈ B n,
      δ ≤ (Window.mesh h n).val * ‖x-y‖)
    (hg : g.On (fun i => C (j i)))
    (hr : ∀ᶠ i in l, Resets (C (j i)) (B (j i)) ∧ A (j i) ∩ C (j i) ⊆ B (j i))
    (hp : ∀ᶠ i in l, DependsOn (P i).source (C (j i)))
    {m : ℝ} (hm : 0 < m) (hv : ∀ᶠ i in l, m ≤ ((fieldMeasure (P i)).mass : ℝ))
    (he : Dominates l (fun i => B (j i)) (fun _ => vacuum)
      (fun i => (fieldMeasure (P i)).toMeasure)) :
    Discards h l j g (fun i => A (j i)) (fun i => (normalizedLaw (fieldMeasure (P i))).toMeasure) := by
  intro W hw hb hd hw' F
  let Y i := predictOld (B (j i)) (W i)
  have hy (i) : TestBound (Y i) 1 := projected_test _ ⟨hw i,hb i⟩
  have hu (i) : Valid (fun σ => |Y i σ|) :=
    ⟨(hy i).1.abs,fun σ => ⟨abs_nonneg _,(hy i).2 σ⟩⟩
  have hd' (i) : DependsOn (fun σ => |Y i σ|) (B (j i)) :=
    fun _ _ he' => congrArg abs (predictOld_on _ _ he')
  have ht := hw'.wall hQ hν hS hj hw hb hd ha hδ hz
  refine squeeze_zero_norm' ?_ ((he.normalize hm hv).transfer hu hd' ht)
  filter_upwards [hr,hg.decision F,hp,hv,hd] with i hi hsi hpi hvi hdi
  have hx := g.valid hS F i
  have hx' : TestBound (g.score F i) 1 := ⟨hx.1,hx.abs⟩
  rw [Real.norm_eq_abs,hi.1.inserted_pair hi.2 hpi (hm.trans_le hvi) hx hsi ⟨hw i,hb i⟩ hdi]
  refine abs_integral_le_integral_abs.trans
    (integral_mono ((hx'.mul (hy i)).integrable _).abs ((hu i).int _) fun σ => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hx.abs _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
