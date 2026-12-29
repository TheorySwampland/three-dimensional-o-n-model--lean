module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Rectangle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Layer.Operator

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror

open Critical Scaling Strong Filter MeasureTheory
open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time
open StatisticalMechanics.CenterPlane (observed)
open Cone.Ray (Beyond smooth)
open Light.Plane (family count Discrete rowOn)
open Light.Ultra (operator vector operators sections)
open Light.Edge (genuine)
open Separation.Transfer (Square)
open scoped Topology ComplexInnerProductSpace

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {μ : FieldLaw 2}
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing} {E : Set ℂ}
    {t : ℕ → ℝ} {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
    {i : Fin 2} {b : Bool} {m : ℕ → ℤ} {D c d : ℝ}
    {ξ η : sections (family ν)} {X : operators Light.Wave.Layer}
    {B : ℕ → Finset UniqueCFT.Entropy.Sweep.Site}

open Hole.Rectangle (Side hole collar coord)
open Hole.Layer (localOp localOp_norm localOp_on)
open Light.Plane (nested_le)

variable {u v : ℂ} {δ M w : ℝ}

local notation "scale(" f ")" => (fun n => (Subtype.val (f n))⁻¹)

set_option maxHeartbeats 1000000 in
/-- The four actual resampling operators satisfy the separated
comparison, with a single axis and orientation for each piece. -/
theorem piece
    (r : Realization ρ ν.toMeasure μ π G (fun n => Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (A : Strip a (Local.rectangle u v)) (x : Lp ℝ 2 μ.toMeasure)
    (hA : Square ρ (fun n => A.F n ∘ π n) (⇑x ∘ G))
    (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)
    (hu : (U : Filter ℕ) ≤ atTop)
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (ho : ∀ j, coord u j ≤ coord v j) (hδ : 0 < δ) (hw : 0 < w) (j : Side) :
    let Y := hole scale(a) u v δ M w
    let Z := collar scale(a) u v δ M w
    ∃ (i : Fin 2) (b : Bool), ∀ {c d : ℝ}, 0 < c → 0 < d →
      ∀ {ξ η : sections (family ν)}, Discrete hν t ξ → Discrete hν t η →
      ∃ R : ℝ, ∀ p q, Beyond U t R p → Beyond U t R q →
    let L := operator U (Transfer.whole (A.row hν) (A.row_norm hν))
    let T := operator U (genuine ν W (localOp Y Z j))
    let x := Cone.Ray.move hν U i b p (smooth hν U (count t c) (vector U ξ))
    let y := Cone.Ray.move hν U i b q (smooth hν U (count t d) (vector U η))
    Tendsto (fun s : ℝ =>
      ⟪x,L (smooth hν U (count t s) (T y))⟫ -
      ⟪x,T (smooth hν U (count t s) (L y))⟫) (𝓝[>] 0) (𝓝 0) := by
  have hscale : ∀ n, Real.exp (t n) = (a n).val⁻¹ := fun n =>
    ((congrArg Inv.inv (he n)).trans (inv_inv _)).symm
  have hh : (fun n => Real.exp (t n)) = scale(a) := funext hscale
  obtain ⟨i,b,m,D,_,hsep⟩ := strip_piece A t hscale (M := M) hδ hw j
  rw [hh] at hsep

  have hr : Tendsto scale(a) U atTop := by
    rw [← hh]
    exact Real.tendsto_exp_atTop.comp (ht.mono_left hu)
  let Y := hole scale(a) u v δ M w
  let Z := collar scale(a) u v δ M w
  have hd : ∀ᶠ n in U, Hole.Layer.separated Y Z n :=
    Hole.Rectangle.eventually_separated hr ho hδ hw
  have hX : ∀ᶠ n in U, rowOn W (localOp Y Z j) n (Y j n ∪ Z j n) :=
    localOp_on Y Z (nested_le U hW) hd j
  refine ⟨i,b,fun {_ _} hc hd {_ _} hξ hη => ?_⟩
  exact vanish r hν hS ha hl A x hA ht he hu hW hX (localOp_norm Y Z j)
    (hsep.filter_mono hu) hc hd hξ hη

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror
end
