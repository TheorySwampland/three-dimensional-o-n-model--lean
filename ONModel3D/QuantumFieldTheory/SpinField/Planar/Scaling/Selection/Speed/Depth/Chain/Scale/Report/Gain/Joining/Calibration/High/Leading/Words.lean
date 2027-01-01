module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Leading.Position
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Zoom
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Follow

/-! Encode every positioned word as a clean table. Its small change
of location on the exterior is a convergent family of tables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Leading

open Critical Network Network.Flow Finset Filter
open Mobius (Inner Outer)
open Mobius.Table (Clean Converges monic stretch zoom)
open QFTInfra.Foundation (Point)
open Mark (encode word)
open Slot (shrinkBy)
open Letter.Period.Magnetic.Short (lens)
open scoped Classical Topology

variable {w : Family} {B : Spacing}

def code (δ : ℝ) (w : Family) := encode δ (word ℝ w)

theorem clean (δ : ℝ) {V : Set (Point 2)} (hw : Mark.Interior w)
    (hv : ∀ i, (w.2 i).center ∈ V) : code δ w ∈ Clean V := by
  let i := fun j => (w.2 j).pin.2.2
  let x := fun j => (w.2 j).center
  have he : code δ w = (∏ j, (w.2 j).first^δ) • monic i x := by
    rw [code,Mark.encode_word,monic,← Finset.prod_smul]
    refine Finset.prod_congr rfl fun j _ => ?_
    unfold i x
    cases w.2 j <;> rfl
  rw [he]
  exact (Clean V).smul_mem _ (Mobius.Table.clean_monic i hw.2 hv)

theorem code_place (δ : ℝ) (q : Sphere) (w : Family) :
    code δ (place q w) = zoom δ q.1 q.2.val (code δ w) := by
  rw [code,← place_word,Mark.encode_affine]
  rfl

theorem code_shrink (δ : ℝ) (t : Spacing) (w : Family) :
    code δ (shrinkBy t w) = stretch δ t.val (code δ w) := by
  have he : word ℝ (shrinkBy t w) = word ℝ (place (0,t) w) := by
    unfold Mark.word
    refine prod_congr rfl fun i _ => ?_
    change Mark.token ℝ ((w.2 i).scale t).pin = Mark.token ℝ (Mark.placeLeg (0,t) (w.2 i).pin)
    cases w.2 i <;> simp [Item.scale,Item.pin,Mark.placeLeg] <;> rfl
  rw [code,he,← code,code_place,Mobius.Table.zoom_zero]

theorem outer_limit (δ : ℝ) (q : Sphere) (hb : 1 < B.val)
    {k : ℕ} (ho : Mark.Exterior w) (hh : Outside (place (0,(remote q B k 0).2) w)) :
    Converges atTop (fun n => code δ (place (remote q B k n) w))
      (code δ (place (0,(remote q B k 0).2) w)) (Outer 0 1) := by
  let V := Set.range (fun i => (w.2 i).center)
  have hu := clean δ (V := V) ⟨ho.1,ho.2.1⟩ (fun i => Set.mem_range_self i)
  have ht := (Converges.const (l := atTop) hu).zoom (remote_limit q hb k)
    tendsto_const_nhds (tendsto_const_nhds (x := δ)) (remote q B k 0).2.property
  simp only [code_place]
  refine ht.mono ?_
  rintro _ ⟨x,⟨i,rfl⟩,rfl⟩
  exact (congrArg (fun x => x ∈ Outer 0 1)
    (place_center (0,(remote q B k 0).2) w i)).mp (hh i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Leading
end
