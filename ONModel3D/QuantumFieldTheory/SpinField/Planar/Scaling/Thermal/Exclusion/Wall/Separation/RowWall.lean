module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.RowPrediction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Generate

/-! A separated moving rectangle, including an unbounded exterior,
screens every weakly invisible angular test. The retaining wall can
have arbitrary shape and need not itself be rectangular. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open Filter MeasureTheory Critical Uniqueness
open NonGaussian (betaChi)
open scoped Topology Classical BoundedContinuousFunction
open QFTInfra.Foundation Recovery
open Recovery.Block (Generates)
open Recovery.Cell (Row read mean)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {ι : Type*} {l : Filter ι} {j : ι → ℕ}
  {h : Realizes ν S p u Q} {D H : ι → Set Site} {W X : ι → Reading}
  {b : ℕ → Recovery.Cut} {V : Set (Point 2)}

open Block.Unit (Moving)
open Stress.Fixed.Gap.Report renaming Test → TestBound

variable {A B : ℕ → Set Site} {δ : ℝ}

theorem WeakZero.wall (hw : WeakZero h l j W)
    (hQ : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hj : Tendsto j l atTop)
    (hm : ∀ i, Measurable (W i)) (hb : ∀ i σ, |W i σ| ≤ 1)
    (hd : ∀ᶠ i in l, DependsOn (W i) (A (j i)))
    (ha : Moving V (Window.mesh h) A)
    (hδ : 0 < δ) (hz : ∀ᶠ n in atTop, ∀ x ∈ A n, ∀ y ∈ B n,
      δ ≤ (Window.mesh h n).val * ‖x-y‖) :
    Tendsto (fun i => ∫ σ, |predictOld (B (j i)) (W i) σ| ∂vacuum) l (𝓝 0) := by
  obtain ⟨b,hi⟩ := Block.generates V Q
  have ho := ha.one hν hS (vanishing_reciprocal h.strict h.pos) h.limit.1 hQ hi hδ hz
  let R i := predictOld (B (j i)) (W i)
  let T (i : ι) (σ : Spin) := if 0 ≤ R i σ then (1:ℝ) else 0
  let Y (i : ι) (σ : Spin) := if 0 ≤ R i σ then (0:ℝ) else 1
  have ht (i) : TestBound (W i) 1 := ⟨hm i,hb i⟩
  have hg (i) := projected_test (B (j i)) (ht i)
  have hs (i) := measurableSet_le (measurable_const (a := (0:ℝ))) (hg i).1
  have pt (i) : Valid (T i) := by
    refine ⟨Measurable.ite (hs i) measurable_const measurable_const,fun σ => ?_⟩
    unfold T
    split <;> simp
  have py (i) : Valid (Y i) := by
    refine ⟨Measurable.ite (hs i) measurable_const measurable_const,fun σ => ?_⟩
    unfold Y
    split <;> simp
  have ht' (i) : DependsOn (T i) (B (j i)) := by
    intro σ τ he
    simp only [T,R,predictOld_on _ _ he]
  have hy' (i) : DependsOn (Y i) (B (j i)) := by
    intro σ τ he
    simp only [Y,R,predictOld_on _ _ he]
  have hu := (hw.remote hν hS hj hm hb hd hi ho
    (.of_forall fun i => ⟨pt i,ht' i⟩)).sub (hw.remote hν hS hj hm hb hd hi ho
      (.of_forall fun i => ⟨py i,hy' i⟩))
  rw [sub_zero] at hu
  refine hu.congr fun i => ?_
  have hv (Z : Reading) (hv : Valid Z) : TestBound Z 1 := ⟨hv.1,hv.abs⟩
  rw [projected_integral ((ht i).integrable _) (pt i).1 (ht' i)
      (((ht i).mul (hv _ (pt i))).integrable _),
    projected_integral ((ht i).integrable _) (py i).1 (hy' i)
      (((ht i).mul (hv _ (py i))).integrable _),
    ← integral_sub ((hg i).mul (hv _ (pt i)) |>.integrable _)
      ((hg i).mul (hv _ (py i)) |>.integrable _)]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  change R i σ * T i σ - R i σ * Y i σ = |R i σ|
  by_cases he : 0 ≤ R i σ
  · simp [T,Y,he,abs_of_nonneg he]
  simp [T,Y,he,abs_of_neg (lt_of_not_ge he)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
