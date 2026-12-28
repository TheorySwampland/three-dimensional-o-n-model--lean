module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Denoise
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Panel.Record

/-! One table chosen from the mark on B competes with every bounded
test on A, even when neither record contains the white panel. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier

open StatisticalMechanics NonGaussian MeasureTheory UniqueCFT.Entropy
open Equator.Window.Ramp
open Budget.Trial Budget.Trial.Magnetic
open Stress.Fixed.Gap.Report (Test)
open Stress.Fixed.Construction.Displacement
open Report.White.Predict (Coord collect vector)

variable {ν : Channel.State} {X d : ℝ} {A B : Finset Site} {Y : Panel}
    {F : Channel.Field → ℝ}

theorem projection (hν : IsFreeBoundaryState betaChi ν) (hab : Disjoint B A)
    (hf : Test F 1) (hF : DependsOn F (B : Set Site)) (hd : 0 < d)
    (hc : cmi (White.table hν X).H (truth B) Y.read (truth A) ≤ d^2/8) :
    ∃ q : Report.Gaussian.Table (Coord Y) → ℝ, Test q 1 ∧
      ∀ H : Channel.Field → ℝ, Test H 1 → DependsOn H (A : Set Site) →
      let g := fun σ => Report.Gaussian.smooth q (vector X Y σ)
      2 * (∫ σ, F σ * H σ ∂ν.toMeasure) - (∫ σ, H σ * H σ ∂ν.toMeasure) ≤
      2 * (∫ σ, F σ * g σ ∂ν.toMeasure) - (∫ σ, g σ * g σ ∂ν.toMeasure) + d := by
  obtain ⟨τ⟩ := nonempty_of_isProbabilityMeasure ν.toMeasure
  let f := F ∘ fillRegion B τ
  let U := A ∪ B ∪ Y.support
  have hu := resamplesWindow_of_gibbs (free_isGibbs hν) U
  have ha : A ⊆ U := Finset.subset_union_left.trans Finset.subset_union_left
  have hb : B ⊆ U := Finset.subset_union_right.trans Finset.subset_union_left
  have hB : B ⊆ U \ A :=
    fun _ h => Finset.mem_sdiff.mpr ⟨hb h, Finset.disjoint_left.mp hab h⟩
  have h₀ : B ⊆ U \ ∅ := by simpa using hb
  have hy : ∀ j ∈ tags Y, j.1 ∈ U := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_union_right _ hi
  have h : Test f 1 := hf.comp (continuous_fill B τ).measurable
  have hr := expect_test ν X (tags Y) h₀ h
  have ho := expect_on ν X hy h₀ f
  have ht (p : Sample) : mark f p = F p.1.1 := Recovery.Panel.fill hF τ _
  obtain ⟨q,hq,he⟩ := through τ hr ho
  have hi := iterated hu X (Finset.empty_subset _) hy h₀ h hr ho
  simp only [ht,he] at hi
  refine ⟨q, hq, fun H hH ha' => ?_⟩
  have hm : Test (fun p : Sample => H p.1.1) 1 := hH.comp measurable_fst.fst
  have hs : On A (tags Y) ∅ (fun p => H p.1.1) :=
    fun _ _ hs _ _ => ha' hs
  have hk := gain hu ha hB hy h hm hs hd (X := X) (by rw [labels]; exact hc)
  dsimp only at hk
  simp only [ht,he] at hk
  rw [spins ν X (hf.mul hH), spins ν X (hH.mul hH)] at hk
  exact hk.trans (add_le_add (denoise hf hq hi) le_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier
end
