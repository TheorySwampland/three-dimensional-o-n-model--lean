module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Narrow.Pass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Buffer.Band
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Axis

/-! Apply the separated comparison to each of the four sides of
a buffered hole. The three strip products then give commutation
with the simultaneous conditional reset. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Narrow

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open Equator.Plane.Bridge (Config)
open Length (Band)
open Equator.Loop.Time
open Light.Ultra (operator)
open Light.Plane (nested nested_le rowOn)
open Light.Recover (pullback)
open Surface.Plane (Hilbert toWhole observe)
open Recovery.Plane.Sheet (Strip)
open Recovery.Plane.Sheet.Mirror (strip_piece)
open Recovery.Plane.Sheet.Mirror.Word (nearer)
open Surface.Plane.Speed.Mirror.Word (distant)
open Recovery.Plane.Hole.Rectangle (Side hole collar coord)
open Recovery.Separation.Transfer (Square)
open Opening.Buffer (localOp localOp_on localOp_norm)
open scoped Topology

variable {χ : ℕ → Band} {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)} {t : ℕ → ℝ}

def insertion (χ : ℕ → Band) (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (ht : Tendsto t U atTop) {a : ℕ → Spacing} {E : Set ℂ} (A : Strip a E) :
    Hilbert χ (nested_le U hW) ht →L[ℂ] Hilbert χ (nested_le U hW) ht :=
  pullback (toWhole χ hW ht) (operator U (rows χ A))

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {μ : FieldLaw 2} {π : ℕ → Ξ → Config} {G : Ξ → Field 2}
    {S : LatticeFamily} {a z : ℕ → Spacing}
    (r : Realization ρ χ μ π G (fun i => Recovery.Strong.Mesh.field S (fun _ => z i) (a i)))
    (hS : IsRawField S) (h : Reheat.Realization S χ a z μ)
    (hu : (U : Filter ℕ) ≤ atTop)
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (ht : Tendsto t atTop atTop)
    (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)
    {u v : ℂ} {δ M w : ℝ}

local notation "R" => (fun n => (Subtype.val (a n))⁻¹)

set_option maxHeartbeats 1200000 in
include r hS h he in
theorem joint_commute (A : Strip a (Recovery.Plane.Local.rectangle u v))
    (x : Lp ℝ 2 μ.toMeasure) (hA : Square ρ (fun n => A.F n ∘ π n) (⇑x ∘ G))
    (ho : ∀ j, coord u j ≤ coord v j) (hδ : 0 < δ) (hw : 0 < w)
    (hs : Surface.Strip.StripTest χ hW (ht.mono_left hu)) :
    let Y := hole R u v δ M w
    let Z := collar R u v δ M w
    Commute (insertion χ hW (ht.mono_left hu) A)
      (observe χ (nested_le U hW) (ht.mono_left hu) (Buffer.joint χ Y Z Finset.univ)) := by
  let Y := hole R u v δ M w
  let Z := collar R u v δ M w
  have hscale : ∀ n, Real.exp (t n) = R n := fun n =>
    ((congrArg Inv.inv (he n)).trans (inv_inv _)).symm
  have hh : (fun n => Real.exp (t n)) = R := funext hscale
  have hr : Tendsto R U atTop := by
    rw [← hh]
    exact Real.tendsto_exp_atTop.comp (ht.mono_left hu)
  have hsep : ∀ᶠ n in U, Recovery.Plane.Hole.Layer.separated Y Z n :=
    Recovery.Plane.Hole.Rectangle.eventually_separated hr ho hδ hw
  have hr' := fun n => (hscale n).symm
  have hf := Recovery.Plane.Hole.Rectangle.framed (u := u) (v := v) (δ := δ) (M := M)
    (nested U W) hr' hw.le
  refine Buffer.pass χ hW (ht.mono_left hu) Y Z hsep hf
    (Buffer.three_of_strip χ hW (ht.mono_left hu) hr' ho hδ hw hs) (fun j => ?_)
  obtain ⟨i,b,m,D,_,hside⟩ := strip_piece A t hscale (M := M) hδ hw j
  rw [hh] at hside
  have hX : ∀ᶠ n in U, rowOn W (localOp χ Y Z j) n (Y j n ∪ Z j n) :=
    localOp_on χ Y Z (nested_le U hW) hsep j
  refine commute χ hW (ht.mono_left hu) (hf j) (localOp_on χ Y Z (nested_le U hW) hsep j)
    (.of_forall fun _ => Recovery.Plane.Hole.Project.T_star _ _ _) (i := i) (b := b) ?_
  intro ξ η hξ hη
  have hm := (hside.filter_mono hu).mono fun _ hn => hn.1
  obtain ⟨f,hf',hshift⟩ := displacement r hS h A x hA t ht he U hu
  obtain ⟨C,L,hC,hx⟩ := distant (ht.mono_left hu) i b hm hξ
  obtain ⟨F,L',hF,hy⟩ := distant (ht.mono_left hu) i b hm hη
  refine ⟨max L L',fun p q hp hq => ?_⟩
  exact order_limit A hu (ht.mono_left hu) he hW hX (localOp_norm χ Y Z j)
    ((hside.filter_mono hu).mono fun _ hn => hn.2) zero_lt_one zero_lt_one hC hF
    (hx p (nearer (le_max_left _ _) hp)) (hy q (nearer (le_max_right _ _) hq)) hf' hshift

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Narrow
end
