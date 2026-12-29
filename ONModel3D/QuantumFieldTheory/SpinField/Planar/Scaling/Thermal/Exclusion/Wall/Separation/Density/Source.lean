module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Cluster
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Split

/-! Pass to signed Borel sources. The support can be any subset of
the inner cube. There is only one uniform first-prediction bound,
taken at the outer radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density

open Filter MeasureTheory StatisticalMechanics Critical Uniqueness
open scoped Topology
open Selection.Threshold (Fiber)
open Detection.Positive.Cross renaming Frame → PhysicalFrame
open Detection.Mixing (PositivePlane Order)
open Stiffness.Markov (upper)
open Stress.Fixed.Gap.Report renaming Test → TestBound
open Stress.Fixed (prediction IsBoundedObservable)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {u : ℕ → ℕ} {Q : FieldLaw 2} {ι : Type*} {j : ι → ℕ} {h : Realizes ν S p u Q}
    {P : Fiber} [CompleteSpace P.E] {l : Filter ι} {C : PhysicalFrame P l} {W X : ι → Reading}
    {Ω : P.E} {r d : ι → ℕ} {B : ℝ}

theorem MagneticSpan.source (hd : MagneticSpan h j C) (hS : IsRawField S)
    (hc : PositivePlane C) (ho : ∀ χ, Order P χ)
    (hΩ : Ω ∈ P.magnetic) (ha : Represents C (fun _ _ => 1) Ω)
    (hw : ∀ i, TestBound (W i) 1) (hs : ∀ᶠ i in l, DependsOn (W i) (upper 2 0))
    (hz : WeakZero h l j W) (hl : Detection.Mixing.Local C r d)
    (hr : ∀ᶠ i in l, 0 < r i ∧ r i ≤ d i) (hb : 0 < B)
    (hX : ∀ᶠ i in l, IsBoundedObservable (X i) ∧ DependsOn (X i) (box (r i-1) : Set Site) ∧
      prediction (X i) (r i) ≤ B) :
    Tendsto (fun i => ∫ σ, behind (d i) (X i) σ * W i σ ∂vacuum) l (𝓝 0) := by
  have hp (b : Bool) :
      Tendsto (fun i => ∫ σ, behind (d i) (part (r i) (X i) b) σ * W i σ ∂vacuum) l (𝓝 0) := by
    refine hd.positive hS hc ho hΩ ha hw hs hz hl
      (hr.mono fun _ hi => hi.2) hb (Z := fun i => part (r i) (X i) b) ?_
    filter_upwards [hr,hX] with i hi hj
    obtain ⟨he,hp⟩ := part_cost hi.1 hj.1 hj.2.1 b
    exact ⟨he,part_nonneg _ _ b,hp.trans hj.2.2⟩
  have he := (hp true).sub (hp false)
  rw [sub_zero] at he
  refine he.congr' ?_
  filter_upwards [hr,hX,hs] with i hi hj hk
  exact (part_pair hi.1 hi.2 hj.1 hj.2.1
    (show IsBoundedObservable (W i) from ⟨(hw i).1,1,(hw i).2⟩) hk).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density
