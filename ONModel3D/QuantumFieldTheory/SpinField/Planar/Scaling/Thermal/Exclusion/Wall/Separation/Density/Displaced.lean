module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Shelter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.PlaneErasure

/-! Erasure with the sheet strictly between the two sources.
The upper observation may read the entire outside of the opening
in the upper half space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat

open Filter MeasureTheory Critical Uniqueness QFTInfra.Foundation
open NonGaussian (betaChi)
open scoped Topology BoundedContinuousFunction
open QFTInfra.LatticeMaximalCorrelation (shift translate)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {ι : Type*} {l : Filter ι} {j : ι → ℕ}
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

def Path (u : ℕ → ℕ) (l : Filter ι) (j : ι → ℕ)
    (i k : Fin 3) (L : ι → Set Site) (A : ℕ → Set Site)
    (a₀ a₃ : ι → ℤ) (b : ι → ℕ) (v : ι → Site) : Prop :=
  ∃ (n : ι → ℕ) (q : ℕ) (a₁ a₂ : ι → ℤ), Tendsto n l atTop ∧
    ∀ᶠ w in l, Clearance (a₀ w) (a₁ w) (a₂ w) (a₃ w) (n w) ∧
      Lane i k (L w) (A (j w)) (v w) (a₁ w) (a₂ w) (n w) q (b w) (u (j w))

theorem displaced (g : Sheet h l j t I) (F : Decision I)
    (hQ : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hj : Tendsto j l atTop)
    (hg : g.On L) (hw : WeakZero h l j W) (hm : ∀ a, Measurable (W a))
    (hb : ∀ a σ, |W a σ| ≤ 1)
    (hd : ∀ᶠ a in l, DependsOn (W a) (upper i (a₃ a) ∩ (A (j a))ᶜ))
    (ho : Opening h A K) (ht : Tails l j K k P b)
    (hik : i ≠ k) (hT : Current.BoundedTwist) (hB : 0 < B) (hr : Tendsto r l atTop)
    (hl : ∀ᶠ w in l, Loaded i (a₀ w) (a₃ w) (x₀ w) (y₀ w) (r w) B (P w))
    (hs : ∀ᶠ w in l, Shelter k (K (j w)) (x₀ w) (y₀ w) (r w) (b w))
    {c : ℝ} (hc : 0 < c) (hp : ∀ᶠ w in l, c ≤ ((fieldMeasure (P w)).mass : ℝ))
    (hpath : Path u l j i k L A a₀ a₃ b v) :
    Tendsto (fun w => ∫ σ, shift (v w) (g.score F w) σ * W w σ
      ∂(normalizedLaw (fieldMeasure (P w))).toMeasure) l (𝓝 0) := by
  obtain ⟨n,q,a₁,a₂,hn,hf⟩ := hpath
  obtain ⟨C,hC,hgap⟩ := loaded_space hT hB hr hl (hf.mono fun _ hj => hj.1)
  let Z (w : ι) := shift (v w) (g.score F w)
  have hz : ∀ᶠ w in l, Panel i (a₁ w) (a₂ w) (Z w) := by
    filter_upwards [hg.decision F,hf] with w hw' hfw
    have hv : Valid (Z w) := shift_valid (g.valid hS F w) _
    refine ⟨⟨⟨hv.1,1,hv.abs⟩,(v w + ·) '' L w,hfw.2.finite.image _,?_,?_⟩,hv.abs⟩
    · rintro _ ⟨x,hx,rfl⟩
      exact hfw.2.support x hx
    · exact shift_on hw' (fun _ hx => Set.mem_image_of_mem _ hx)
  have hu : ∀ᶠ w in l, Tested (upper i (a₃ w)) (W w) :=
    hd.mono fun w h' => ⟨hm w,h'.mono Set.inter_subset_left,hb w⟩
  have hv : Tendsto (fun w => raw (freeState betaChi) (P w).Y
      (Z w * (⇑(P w).X * W w))) l (𝓝 0) := by
    refine unrestricted (q := q) (reflected free_at_chi).1 hik hn hC hgap hz hu ?_
    intro s z h₁ h₂
    have he : ∀ᶠ w in l, |(s w:ℤ)-z w| ≤ b w := by
      filter_upwards [h₁,h₂,hf] with w hsw hzw hfw
      have := hfw.2.width
      rw [abs_le]
      omega
    refine terminal (v := v) g F hQ hν hS hj hg hw hm hb
      (hd.mono fun _ h' => h'.mono Set.inter_subset_right) ho ht he
      (shelter_on hl hs he) ?_ ?_
    · filter_upwards [hf,h₂] with w hfw hzw
      exact hfw.2.misses _ hzw.1
    · refine ⟨_,isCompact_closedBall (0 : Point 2) (q+5),?_⟩
      filter_upwards [hf,h₂] with w hfw hzw
      rw [Metric.mem_closedBall,dist_zero_right]
      exact lane_bound h _ k hfw.2.offset (hzw.2.trans
        (Nat.add_le_add (Nat.mul_le_mul_left _ hfw.2.unit) (Nat.mul_le_mul_left _ hfw.2.unit)))
  refine tendsto_inserted hc hp ?_
  refine hv.congr fun w => integral_congr_ae (.of_forall fun σ => ?_)
  dsimp only [Z,Pi.mul_apply]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat
end
