module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Contact.Interior.Chain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Rectangle.Frame

import Mathlib.Tactic.FinCases

/-! Local recovery from the four strip commutations and three tests of same-layer multiplication. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet

open Critical Scaling Strong Filter MeasureTheory
open Recovery.Plane.Embedding
open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time
open scoped Topology ComplexInnerProductSpace

open Selection.Letter.Packet.Field.Plane (zeroRecord)
open Separation.Transfer (Square)
open Hole.Rectangle (Side hole collar coord)
open Hole.Rectangle.Side
open Hole.Layer (localOp joint both Region)

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {μ : FieldLaw 2}
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure μ π G (fun n => Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {V : Ultrafilter Light.Index} (hv : (V : Filter Light.Index) ≤ Light.mesh U)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)

def Test (Y Z : Side → Region) (j : Side) (D : Finset Side) : Prop :=
  ∃ s : ℝ, 0 < s ∧ Light.Plane.Tested hν hv (ht.mono_left hu) s (localOp Y Z j) (joint Y Z D)

theorem columns {Y Z : Side → Region} {j : Side} {D : Finset Side}
    (hj : j ∉ D) (hd : ∀ᶠ n in U, Hole.Layer.separated Y Z n)
    (hf : Light.Plane.Framed V t (Hole.Layer.patch (Y j) (Z j)))
    (hs : Test hν hu hv ht Y Z j D) (η : Light.Plane.physical hν hv (ht.mono_left hu)) :
    both hν hv (ht.mono_left hu) Y Z η j D := by
  obtain ⟨s,hpos,h⟩ := hs
  exact tested_columns Y Z hν hv (ht.mono_left hu) hj hd hf hpos h η

local notation "R" => (fun n => (Subtype.val (a n))⁻¹)

/-- The same true-mesh filter works for every sufficiently large
frame and every sufficiently thin internal seam. -/
def Separated (_r : Realization ρ ν.toMeasure μ π G (fun n => Mesh.field S z (a n))) : Prop :=
  ∀ (u v : ℂ), u.re ≤ v.re → u.im ≤ v.im → ∀ d : ℝ, 0 < d →
    ∀ (x : Lp ℝ 2 μ.toMeasure), x ∈ lpMeas ℝ ℝ zeroRecord 2 μ.toMeasure →
    (∀ᵐ ω ∂μ.toMeasure, |x ω| ≤ 1) →
    ∀ A : Strip a (Local.rectangle u v), Square ρ (fun n => A.F n ∘ π n) (⇑x ∘ G) →
    ∀ᶠ M : ℝ in atTop, ∀ᶠ w : ℝ in 𝓝[>] 0,
      let Y := hole R u v d M w
      let Z := collar R u v d M w
      let h := ht.mono_left hu
      (∀ j, Commute (A.insertion hν hv h) (Light.Plane.read hν hv h (localOp Y Z j))) ∧
      Test hν hu hv ht Y Z top {bottom,left,right} ∧
      Test hν hu hv ht Y Z bottom {left,right} ∧
      Test hν hu hv ht Y Z left {right}

set_option maxHeartbeats 900000 in
include hS ha hl hn he in
theorem expands (hs : ∀ (U : Ultrafilter ℕ) (hu : (U : Filter ℕ) ≤ atTop),
    ∃ (V : Ultrafilter Light.Index) (hv : (V : Filter Light.Index) ≤ Light.mesh U),
      Separated hν hu hv ht r) :
    Contact.Interior.Expands r := by
  apply Contact.Interior.expands_of_chain r hν hS ha hl hn ht he
  intro u v hre him d hd x x₂ hx hx₂ hg hb hsq U hU
  obtain ⟨V,hV,h⟩ := hs U hU
  obtain ⟨A,hA,h₁,h₂⟩ := of_patch r hν hS ha hl hn hU hV ht he hx hx₂ hb hsq hg
  refine ⟨V,hV,A.insertion hν hV (ht.mono_left hU),
    Strip.insertion_inner hν hU hV ht A,h₁,h₂,?_⟩
  have ho (i : Fin 2) : coord u i ≤ coord v i := by
    fin_cases i
    · exact hre
    · exact him
  have hr (i : ℕ) : R i = Real.exp (t i) := (congrArg Inv.inv (he i)).trans (inv_inv _)
  filter_upwards [h u v hre him d hd x hx hb A hA] with M hM
  filter_upwards [hM, Hole.Reduce.eventually_width hd] with w hw hpos
  have hsep := Hole.Rectangle.eventually_separated (M := M)
    ((Hole.Reduce.inverse_tendsto ha).mono_left hU) ho hd hpos.1
  have hframe := Hole.Rectangle.framed (u := u) (v := v) (δ := d) (M := M) V hr hpos.1.le
  exact ⟨hw.1,columns hν hU hV ht (by decide) hsep (hframe top) hw.2.1 _,
    columns hν hU hV ht (by decide) hsep (hframe bottom) hw.2.2.1 _,
    columns hν hU hV ht (by decide) hsep (hframe left) hw.2.2.2 _⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet
end
