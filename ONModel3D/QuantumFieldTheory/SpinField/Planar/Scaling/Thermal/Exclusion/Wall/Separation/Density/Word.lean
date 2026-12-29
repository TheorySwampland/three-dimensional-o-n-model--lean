module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Infinity.Update

/-! Place a separated word of signed insertions in a lower cube.
Only their individual first predictions enter the cost. The cube is
allowed to approach the separating plane with the lattice spacing. -/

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
open Stress.Fixed.Construction (boxWord)
open Stress.Fixed.Construction.Transfer (group_bounded)
open Stress.Fixed.Construction.WallGate (cost_inner)
open Stress.Fixed.Gap.Compact (ApartAt)
open Stress.Fixed.Gap.Infinity (product_price)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {u : ℕ → ℕ} {Q : FieldLaw 2} {ι : Type*} {j : ι → ℕ} {h : Realizes ν S p u Q}
    {P : Fiber} [CompleteSpace P.E] {l : Filter ι} {C : PhysicalFrame P l} {W : ι → Reading}
    {Ω : P.E} {r d : ι → ℕ} {B : ℝ} {m : ℕ} {x : ι → Fin m → Site}
    {q : ι → Fin m → ℕ} {X : ι → Fin m → Reading}

theorem MagneticSpan.word (hd : MagneticSpan h j C) (hS : IsRawField S)
    (hc : PositivePlane C) (ho : ∀ χ, Order P χ)
    (hΩ : Ω ∈ P.magnetic) (ha : Represents C (fun _ _ => 1) Ω)
    (hw : ∀ i, TestBound (W i) 1) (hs : ∀ᶠ i in l, DependsOn (W i) (upper 2 0))
    (hz : WeakZero h l j W) (hl : Detection.Mixing.Local C r d)
    (hr : ∀ᶠ i in l, 0 < r i ∧ r i ≤ d i) (ht : Current.BoundedTwist) (hb : 0 < B)
    (hX : ∀ᶠ i in l, ApartAt (x i) (q i) ∧
      ∀ k, 2 ≤ q i k ∧ move (x i k) (box (4*q i k)) ⊆ box (r i-1) ∧
        IsBoundedObservable (X i k) ∧ DependsOn (X i k) (box (q i k) : Set Site) ∧
        prediction (X i k) (q i k) ≤ B) :
    Tendsto (fun i => ∫ σ, behind (d i) (boxWord (x i) (X i)) σ * W i σ ∂vacuum)
      l (𝓝 0) := by
  obtain ⟨D,hD,hc'⟩ := cost_inner ht
  refine hd.source hS hc ho hΩ ha hw hs hz hl hr (B := D^m * B^m) (by positivity) ?_
  filter_upwards [hr,hX] with i hi hh
  have hx k := (hh.2 k).2.2.1
  have hy k := (hh.2 k).2.2.2.1
  refine ⟨group_bounded hx (x i) Finset.univ,?_,?_⟩
  · intro σ τ he
    refine Finset.prod_congr rfl fun k _ => hy k fun y hu => he (x i k + y) ?_
    exact (hh.2 k).2.1 ((mem_move _ y).mpr
      (Critical.Cut.box_subset (by omega : q i k ≤ 4*q i k) hu))
  refine (product_price hh.1 (fun k => by have := (hh.2 k).1; omega)
    hi.1 (fun k => (hh.2 k).2.1) hD (fun k => hc' _ (hh.2 k).1) hx hy).trans ?_
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hD.le _)
  have he := Finset.prod_le_prod₀ (s := Finset.univ)
    (fun k _ => Stress.Fixed.prediction_nonneg (X i k) (q i k))
    (fun k _ => (hh.2 k).2.2.2.2)
  simpa using he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density
