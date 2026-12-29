module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.ExteriorTables
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Moment.Sum
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! Keep the original finite sheet while discarding an upper
exterior test, starting from a squared estimate for finite sums of
powers of outer magnetic windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat

open Filter MeasureTheory Critical Uniqueness QFTInfra.Foundation
open NonGaussian (betaChi)
open scoped Topology BoundedContinuousFunction
open QFTInfra.LatticeMaximalCorrelation (shift translate)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {ι : Type} {l : Filter ι} {j : ι → ℕ}
  {h : Realizes ν S p u Q} {t : ℝ} {I : Type*} {g : Sheet h l j t I}
  {v : ι → Site} {x : Point 2} {W : ι → Reading}

open Stress.Fixed (IsBoundedObservable)
open NonGaussian.Threshold (reflected free_at_chi)
open StatisticalMechanics.PhaseDiagram.XY (freeState)
open Recovery.Block.Unit (Moving)
open Stress.Fixed.Shell.Slide (raw upper lower ratioCost)

variable {A : ℕ → Set Site} {K : ℕ → Finset Site} {P : ι → Pair} {D L : ι → Set Site}
    {i k : Fin 3} {n r b : ι → ℕ} {q : ℕ} {s z : ι → ℕ}

variable {x₀ y₀ : ι → Site} {a₀ a₁ a₂ a₃ : ι → ℤ} {B : ℝ}

def OnPowers (h : Realizes ν S p u Q) (l : Filter ι) (j : ι → ℕ)
    (O : Set (Point 2)) (k : Fin 3) (P : ι → Pair) (b : ι → ℕ) : Prop :=
  ∀ s z : ι → ℕ, (∀ᶠ w in l, |(s w:ℤ)-z w| ≤ b w) →
    ∀ U : Ultrafilter ι, (U : Filter ι) ≤ l → ∃ C > (0:ℝ),
      Bridge.PolynomialBound h U j O (fun w => cluster k (P w) (s w) (z w)) C

theorem OnPowers.tables {O : Set (Point 2)} (ht : OnPowers h l j O k P b)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hj : Tendsto j l atTop) : OnTables h l j O k P b := by
  intro s z hs U hu
  obtain ⟨C,hc,hg⟩ := ht s z hs U hu
  exact ⟨C,hc,hg.moments.square hν hS hp (hj.mono_left hu) hc.le
    (fun _ => bounded_cluster ..) (fun _ _ => cluster_nonneg ..)⟩

theorem discard_of_powers (g : Sheet h l j t I)
    (hQ : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hj : Tendsto j l atTop)
    (hg : g.On L) (hd : ∀ᶠ w in l, D w ⊆ upper i 0 ∩ (A (j w))ᶜ)
    (ho : Opening h A K) (hik : i ≠ k) (hprobe : p ≠ 0) (hB : 0 < B)
    (hn : Tendsto n l atTop) (hr : Tendsto r l atTop)
    (hl : ∀ᶠ w in l, Loaded i (left (n w)) (gap (n w)) (x₀ w) (y₀ w) (r w) B (P w))
    (ha : ∀ᶠ w in l, Layout i k (L w) (A (j w)) (n w) q (b w) (u (j w)))
    (hf : ∀ᶠ w in l, r w ≤ q*n w ∧ -((q*n w:ℕ):ℤ) ≤ x₀ w k ∧
      -((q*n w:ℕ):ℤ) ≤ y₀ w k)
    {d : ℕ} (hd' : 0 < d)
    (hk : ∀ᶠ w in l, box (4*(u (j w)/d)-1) ⊆ K (j w))
    (hs : ∀ᶠ w in l, Shell.Fits (u (j w)/d) (r w) (b w) (x₀ w) (y₀ w))
    (ht : OnPowers h l j (Chart.exterior d) k P b)
    {c : ℝ} (hc : 0 < c) (hp : ∀ᶠ w in l, c ≤ ((fieldMeasure (P w)).mass : ℝ)) :
    Discards h l j g D (fun w => (normalizedLaw (fieldMeasure (P w))).toMeasure) := by
  exact discard_of_tables g hQ hν hS hj hg hd ho hik Current.bounded_twist hB
    hn hr hl ha hf hd' hk hs (ht.tables hν hS hprobe hj) hc hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat
end
