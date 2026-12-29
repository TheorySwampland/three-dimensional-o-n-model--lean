module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Layer.Column

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Layer

open Filter Finset MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time
open Scaling.Equator.Loop.Time.Light
open Scaling.Equator.Loop.Time.Light.Plane (clock inclusion placement read read_inner vacuumPhysical)
open scoped ComplexInnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {U : Ultrafilter ℕ} {V : Ultrafilter Index} {t : ℕ → ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hv : (V : Filter Index) ≤ mesh U)
    (ht : Tendsto t U atTop) {ι : Type} [DecidableEq ι] (Y Z : ι → Region)


def both (η : Light.Plane.physical hν hv ht) (j : ι) (S : Finset ι) : Prop :=
  column hν hv ht Y Z j S (vacuumPhysical hν hv ht) ∧ column hν hv ht Y Z j S η

/-- Each additional hole requires the multiplication formula on only
the vacuum and the first magnetic column. -/
inductive Chain (η : Light.Plane.physical hν hv ht) : Finset ι → Prop where
  | empty : Chain η ∅
  | insert {j : ι} {S : Finset ι} (hj : j ∉ S)
      (hm : both hν hv ht Y Z η j S) (tail : Chain η S) : Chain η (insert j S)

theorem single_chain (η : Light.Plane.physical hν hv ht) (j : ι) :
    Chain hν hv ht Y Z η {j} :=
  .insert (notMem_empty j) ⟨column_empty hν hv ht Y Z j _,column_empty hν hv ht Y Z j _⟩ .empty

theorem column_eq {j : ι} {S : Finset ι} {y : Light.Plane.physical hν hv ht}
    (he : column hν hv ht Y Z j S y) :
    read hν hv ht (joint Y Z (insert j S)) y =
      read hν hv ht (localOp Y Z j) (read hν hv ht (joint Y Z S) y) := by
  apply ext_inner_left ℂ
  exact he

variable (L : Light.Plane.physical hν hv ht →L[ℂ] Light.Plane.physical hν hv ht)
    {η : Light.Plane.physical hν hv ht}
    (h₁ : L (vacuumPhysical hν hv ht) = η)
    (hc : ∀ j, Commute L (read hν hv ht (localOp Y Z j)))
    {S : Finset ι} (hm : Chain hν hv ht Y Z η S)

include h₁ hc hm

theorem pass :
    read hν hv ht (joint Y Z S) η =
      L (read hν hv ht (joint Y Z S) (vacuumPhysical hν hv ht)) := by
  induction hm with
  | empty =>
    rw [read_empty]
    exact h₁.symm
  | @insert j S _ h _ ih =>
    have hA := column_eq hν hv ht Y Z h.2
    have hB := column_eq hν hv ht Y Z h.1
    rw [hA,hB,ih]
    exact DFunLike.congr_fun (hc j).eq.symm _

theorem match_elements (hL : ∀ x y, ⟪x,L y⟫ = ⟪L x,y⟫)
    {ξ : Light.Plane.physical hν hv ht} (h₂ : L η = ξ) :
    ⟪placement hν hv ht η,Ultra.operator V (joint Y Z S) (placement hν hv ht η)⟫ =
      ⟪placement hν hv ht ξ,Ultra.operator V (joint Y Z S) (Ultra.vector V Wave.state)⟫ := by
  rw [← Light.Plane.placement_vacuum hν hv ht,← read_inner,← read_inner,
    pass hν hv ht Y Z L h₁ hc hm,
    hL,h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Layer
end
