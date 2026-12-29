module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Exchange.Symmetric
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Piece
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Interior

/-! Each buffered resampling commutes with the genuine symmetric magnetic insertion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Exchange

open Critical Scaling Strong Filter MeasureTheory
open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time
open Light.Plane (nested nested_le)
open Separation.Transfer (Square)
open Hole.Rectangle (Side hole collar coord)
open Hole.Layer (localOp localOp_on)
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {μ : FieldLaw 2}
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure μ π G (fun n => Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)

local notation "R" => (fun n => (Subtype.val (a n))⁻¹)

include r hS ha hl he in
theorem piece {u v : ℂ} (A : Strip a (Local.rectangle u v)) (x : Lp ℝ 2 μ.toMeasure)
    (hA : Square ρ (fun n => A.F n ∘ π n) (⇑x ∘ G))
    (ho : ∀ i, coord u i ≤ coord v i) {δ M w : ℝ} (hδ : 0 < δ) (hw : 0 < w) (j : Side) :
    let Y := hole R u v δ M w
    let Z := collar R u v δ M w
    let h := ht.mono_left hu
    Commute (A.insertion hν (nested_le U hW) h)
      (Light.Plane.read hν (nested_le U hW) h (localOp Y Z j)) := by
  let Y := hole R u v δ M w
  let Z := collar R u v δ M w
  have hr (i : ℕ) : R i = Real.exp (t i) := (congrArg Inv.inv (he i)).trans (inv_inv _)
  have hframe := Hole.Rectangle.framed (u := u) (v := v) (δ := δ) (M := M) (nested U W) hr hw.le
  have hsep := Hole.Rectangle.eventually_separated (M := M)
    ((Hole.Reduce.inverse_tendsto ha).mono_left hu) ho hδ hw
  obtain ⟨i,b,h⟩ := Mirror.piece (M := M) r hν hS ha hl A x hA ht he hu hW ho hδ hw j
  refine symmetric hν hW (ht.mono_left hu) (A.row_norm hν) (hframe j)
    (localOp_on Y Z (nested_le U hW) hsep j) (.of_forall fun _ => Hole.Project.T_star _ _ _)
    (i := i) (b := b) ?_
  exact fun {_ _} hξ hη => h zero_lt_one zero_lt_one hξ hη

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Exchange
end
