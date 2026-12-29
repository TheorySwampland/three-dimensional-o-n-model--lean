module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Clamp.Inner.Magnetic.Project
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Clamp.Inner.Factor

/-! Finite separated expansions preserve the magnetic scalar property of the true forecast. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Clamp.Inner.Magnetic

open Critical Filter MeasureTheory Set UniqueCFT.Entropy Loop.Time.Light
open NonGaussian (betaChi)
open Equator.Plane (block)
open Equator.Plane.Bridge (Config)
open Entry (Head Rim rim)
open Recovery.Plane (Realization)
open Recovery.Plane.Contact.Interior (Expands)
open Recovery.Strong.Mesh (field)
open scoped Topology Matrix.Norms.L2Operator

local notation "Word" => UniqueCFT.Entropy.Pattern

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Config} {g : Ξ → Field 2} {ν : ProbabilityMeasure Config}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing} {μ : FieldLaw 2}
    {t : ℕ → ℝ} {V : Ultrafilter Index} {A C B D : Set ℂ}

local notation "Aₛ" => sites t alignedPose A
local notation "Cₛ" => sites t alignedPose C
local notation "Bₛ" => sites t alignedPose B
local notation "Dₛ" => sites t alignedPose D

private theorem mem_finite_reading {E : Type} [Fintype E] [MeasurableSpace E]
    [MeasurableSingletonClass E] {q : Config → E} (hq : Measurable q) (f : E → ℝ) :
    MemLp (f ∘ q) 2 ν.toMeasure := by
  have hf := (measurable_of_countable f).comp hq
  refine MemLp.of_bound hf.aestronglyMeasurable (∑ x, ‖f x‖) (.of_forall fun σ => ?_)
  exact Finset.single_le_sum (f := fun x => ‖f x‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ (q σ))

set_option maxHeartbeats 900000 in
theorem sum {I : Type} [Fintype I]
    (r : Realization ρ ν.toMeasure μ π g (fun n => field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hlim : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (hμ : μ.toMeasure ≠ Measure.dirac (0 : Field 2)) (ht : Tendsto t atTop atTop)
    (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹) (hi : Expands r)
    (hj : Tendsto (Prod.fst : Index → ℕ) V atTop)
    (hA : Sweep.Window A) (hC : Sweep.Window C) (hB : Sweep.Window B) (hD : Sweep.Window D)
    (hAC : A ⊆ C) (hCB : C ⊆ B) (hBD : B ⊆ D)
    (hsep : Disjoint (closure C) (closure (D \ B))) (k : ℕ → ℕ)
    (htZ : Rows.Digits ρ ν μ π g (fun n => Dₛ n \ Bₛ n) k)
    {d : I → ∀ p : Index, Rim (Aₛ p.1) (Cₛ p.1) (k p.1) → ℂ}
    {W : I → ∀ p : Index, Rim (Aₛ p.1) (Cₛ p.1) (k p.1) →
      Rim (Cₛ p.1) (Bₛ p.1) (k p.1) → Rim (Bₛ p.1) (Dₛ p.1) (k p.1) → ℝ}
    (hd : ∀ i p u, ‖d i p u‖ ≤ 1)
    (hW : ∀ i, Multiply.Signal ρ μ π g Prod.fst V (fun p σ =>
      W i p (rim (Aₛ p.1) (Cₛ p.1) (k p.1) σ) (rim (Cₛ p.1) (Bₛ p.1) (k p.1) σ)
        (rim (Bₛ p.1) (Dₛ p.1) (k p.1) σ))) :
    Multiply.Magnetic.ComplexScalar ρ μ π g V (fun p σ =>
      let z₀ := rim (Bₛ p.1) (Dₛ p.1) (k p.1) σ
      let T := Sites.table ν (Aₛ p.1) (Cₛ p.1) (Bₛ p.1) (Dₛ p.1) (k p.1)
      ∑ u, ∑ y, ((ringColumn T u (y,z₀) / massZ T z₀ : ℝ) : ℂ) *
        (∑ i, d i p u * (W i p u y z₀ : ℂ))) := by
  classical
  let P (i : I) (p : Index) (z₀ : Rim (Bₛ p.1) (Dₛ p.1) (k p.1)) : ℂ :=
    let T := Sites.table ν (Aₛ p.1) (Cₛ p.1) (Bₛ p.1) (Dₛ p.1) (k p.1)
    ∑ u, ∑ y, ((ringColumn T u (y,z₀) / massZ T z₀ : ℝ) : ℂ) *
      (d i p u * (W i p u y z₀ : ℂ))
  have hP (i : I) : Multiply.Magnetic.ComplexScalar ρ μ π g V
      (fun p σ => P i p (rim (Bₛ p.1) (Dₛ p.1) (k p.1) σ)) :=
    project r hν hS ha hlim hμ ht he hi hj hA hC hB hD hAC hCB hBD hsep k htZ (hd i) (hW i)
  have hmem (c : ℂ → ℝ) (i : I) (p : Index) :
      MemLp (fun σ => c (P i p (rim (Bₛ p.1) (Dₛ p.1) (k p.1) σ))) 2 ν.toMeasure :=
    mem_finite_reading (Entry.measurable_rim _ _ _) (c ∘ P i p)
  have heq (p : Index) (z₀ : Rim (Bₛ p.1) (Dₛ p.1) (k p.1)) :
      (∑ i, P i p z₀) =
        let T := Sites.table ν (Aₛ p.1) (Cₛ p.1) (Bₛ p.1) (Dₛ p.1) (k p.1)
        ∑ u, ∑ y, ((ringColumn T u (y,z₀) / massZ T z₀ : ℝ) : ℂ) *
          (∑ i, d i p u * (W i p u y z₀ : ℂ)) := by
    dsimp only [P]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
  constructor
  · have hr := Scalar.sum Finset.univ r.mesh r.field (fun i _ => (hP i).re)
      (fun i _ => hmem Complex.re i)
    exact hr.congr r.mesh (.of_forall fun p => .of_forall fun σ => by
      simpa only [Complex.re_sum] using congrArg Complex.re
        (heq p (rim (Bₛ p.1) (Dₛ p.1) (k p.1) σ)))
  · have hm := Scalar.sum Finset.univ r.mesh r.field (fun i _ => (hP i).im)
      (fun i _ => hmem Complex.im i)
    exact hm.congr r.mesh (.of_forall fun p => .of_forall fun σ => by
      simpa only [Complex.im_sum] using congrArg Complex.im
        (heq p (rim (Bₛ p.1) (Dₛ p.1) (k p.1) σ)))

set_option maxHeartbeats 1100000 in
theorem separated_coefficient {I K L : Type} [Fintype I] [DecidableEq I] [Fintype K] [Fintype L]
    (r : Realization ρ ν.toMeasure μ π g (fun n => field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hlim : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (hμ : μ.toMeasure ≠ Measure.dirac (0 : Field 2)) (ht : Tendsto t atTop atTop)
    (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹) (hi : Expands r)
    (hj : Tendsto (Prod.fst : Index → ℕ) V atTop)
    (hA : Sweep.Window A) (hC : Sweep.Window C) (hB : Sweep.Window B) (hD : Sweep.Window D)
    (hAC : A ⊆ C) (hCB : C ⊆ B) (hBD : B ⊆ D)
    (hsep : Disjoint (closure C) (closure (D \ B))) (k : ℕ → ℕ)
    (htZ : Rows.Digits ρ ν μ π g (fun n => Dₛ n \ Bₛ n) k)
    (b : ∀ p : Index, Head (Aₛ p.1) (Cₛ p.1) (k p.1) → I) (r₀ : ℝ)
    (T : ∀ p : Index, Matrix (Word (block (k p.1) (Aₛ p.1))) (Word (block (k p.1) (Aₛ p.1))) ℂ)
    (hT : ∀ p, ‖T p‖ ≤ 1)
    (f : K → ∀ p : Index, Head (Aₛ p.1) (Cₛ p.1) (k p.1) → ℂ)
    (h : L → ∀ p : Index, Head (Aₛ p.1) (Cₛ p.1) (k p.1) → ℂ)
    (F : K → ∀ p : Index, Rim (Aₛ p.1) (Cₛ p.1) (k p.1) →
      Rim (Cₛ p.1) (Bₛ p.1) (k p.1) × Rim (Bₛ p.1) (Dₛ p.1) (k p.1) → ℝ)
    (H : L → ∀ p : Index, Rim (Aₛ p.1) (Cₛ p.1) (k p.1) →
      Rim (Cₛ p.1) (Bₛ p.1) (k p.1) × Rim (Bₛ p.1) (Dₛ p.1) (k p.1) → ℝ)
    (hf : ∀ i p w, ‖f i p w‖ ≤ 1) (hh : ∀ j p w, ‖h j p w‖ ≤ 1)
    (hF : ∀ i, Multiply.Signal ρ μ π g Prod.fst V (fun p σ =>
      F i p (rim (Aₛ p.1) (Cₛ p.1) (k p.1) σ) (rim (Cₛ p.1) (Bₛ p.1) (k p.1) σ,
        rim (Bₛ p.1) (Dₛ p.1) (k p.1) σ)))
    (hH : ∀ j, Multiply.Signal ρ μ π g Prod.fst V (fun p σ =>
      H j p (rim (Aₛ p.1) (Cₛ p.1) (k p.1) σ) (rim (Cₛ p.1) (Bₛ p.1) (k p.1) σ,
        rim (Bₛ p.1) (Dₛ p.1) (k p.1) σ)))
    (hscale : ∀ i, Multiply.Signal ρ μ π g Prod.fst V (fun p σ =>
      labelScale (Sites.table ν (Aₛ p.1) (Cₛ p.1) (Bₛ p.1) (Dₛ p.1) (k p.1)) (b p) r₀
        (rim (Aₛ p.1) (Cₛ p.1) (k p.1) σ) (rim (Cₛ p.1) (Bₛ p.1) (k p.1) σ,
          rim (Bₛ p.1) (Dₛ p.1) (k p.1) σ) i)) :
    Multiply.Magnetic.ComplexScalar ρ μ π g V (fun p σ =>
      let q := Sites.table ν (Aₛ p.1) (Cₛ p.1) (Bₛ p.1) (Dₛ p.1) (k p.1)
      coefficient (massZ q) (regularized q (b p) r₀) (T p)
        (separated (fun i => f i p) (fun i u s => (F i p u s : ℂ)))
        (separated (fun j => h j p) (fun j u s => (H j p u s : ℂ)))
        (rim (Bₛ p.1) (Dₛ p.1) (k p.1) σ)) := by
  let q (p : Index) := Sites.table ν (Aₛ p.1) (Cₛ p.1) (Bₛ p.1) (Dₛ p.1) (k p.1)
  let d (e : L × I × K × I) (p : Index) (u : Rim (Aₛ p.1) (Cₛ p.1) (k p.1)) :=
    coreCoefficient (q p) (b p) (T p) (f e.2.2.1 p) (h e.1 p) u e.2.2.2 e.2.1
  let W (e : L × I × K × I) (p : Index) (u : Rim (Aₛ p.1) (Cₛ p.1) (k p.1))
      (y : Rim (Cₛ p.1) (Bₛ p.1) (k p.1)) (z₀ : Rim (Bₛ p.1) (Dₛ p.1) (k p.1)) :=
    (F e.2.2.1 p u (y,z₀) * H e.1 p u (y,z₀)) *
      (labelScale (q p) (b p) r₀ u (y,z₀) e.2.2.2 * labelScale (q p) (b p) r₀ u (y,z₀) e.2.1)
  have hq (p : Index) : ∀ w s, 0 ≤ q p w s := Sites.table_nonneg ν (k p.1)
  have hd (e : L × I × K × I) (p : Index) (u : Rim (Aₛ p.1) (Cₛ p.1) (k p.1)) :
      ‖d e p u‖ ≤ 1 := by
    simpa only [d,mul_one] using norm_coreCoefficient_le (hq p) (b p) (hT p)
      zero_le_one zero_le_one (hf e.2.2.1 p) (hh e.1 p) u e.2.2.2 e.2.1
  have hW (e : L × I × K × I) : Multiply.Signal ρ μ π g Prod.fst V (fun p σ =>
      W e p (rim (Aₛ p.1) (Cₛ p.1) (k p.1) σ) (rim (Cₛ p.1) (Bₛ p.1) (k p.1) σ)
        (rim (Bₛ p.1) (Dₛ p.1) (k p.1) σ)) :=
    ((hF e.2.2.1).mul (hH e.1) r.mesh r.field).mul
      ((hscale e.2.2.2).mul (hscale e.2.1) r.mesh r.field) r.mesh r.field
  have hs := sum r hν hS ha hlim hμ ht he hi hj hA hC hB hD hAC hCB hBD hsep k htZ hd hW
  convert hs using 1
  funext p σ
  dsimp only
  rw [coefficient_factor (hq p),Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun y _ => ?_
  simp only [Fintype.sum_prod_type,d,W,q,Complex.star_def,Complex.conj_ofReal,Complex.ofReal_mul,
    mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Clamp.Inner.Magnetic
end
