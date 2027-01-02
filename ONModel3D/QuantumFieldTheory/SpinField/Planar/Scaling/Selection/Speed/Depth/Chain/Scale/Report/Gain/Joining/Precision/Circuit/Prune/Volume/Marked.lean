module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Volume.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed.Graft
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Initial.Moment.Ordinary

/-! The whole exterior is encoded by its graded state, including the
scalar multiplying each marked leg. Ordinary inputs carry no such scalar. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Optic

open Network Network.Flow Finset Critical
open Slot (Mass)
open Calibration.High.Interpret (Stamp)
open Mark.Tree (nodes mem_nodes)
open Letter.Period.Magnetic.Initial.Window (encoded)
open Shield.Spectator.Placed (Avoid Keeps)
open scoped Classical

variable {κ : Type} [Fintype κ] {F : Frame κ} {q u v z a γ : ℝ}
    {θ : Wide} {o : F.Tables} {h : Slot.Room F u θ γ} {x : Table.Map F.Tone}
    {K : Interaction.Kernel 2}

def marked (e : Stamp h a o x) (z : ℝ) (W : Flow.Family) : Mobius.Table :=
  a ^ Flow.count W.2 • Mark.encode z (e.b.state e.L e.D F W)

omit [Fintype κ] in
theorem kept (hA : 1 ≤ F.protect) (hv : v < 1/2) (θ : Wide) (o : F.Tables)
    (P : Slot.Local F v) :
    Keeps hA hv θ o (nodes P.val : Set Item) (Visit.test θ o hA hv P.val) := by
  intro X Y he
  exact he P (fun i => mem_nodes.mpr ⟨i,rfl⟩)

theorem printed (e : Stamp h a o x) (he : e.L = Grade.law K z)
    (hA : 1 ≤ F.protect) (hv : v < 1/2) (P : Slot.Local F v) :
    Printed θ q (Visit.test θ (F.put o θ.width x) hA hv P.val)
      (nodes P.val : Set Item) z K (marked e z P.val) := by
  intro n L hl y hp
  have hf := hl.far (W := P.val) ⟨P.property.1,P.property.2.1⟩
    (fun i => mem_nodes.mpr ⟨i,rfl⟩)
  have hv' := hf.join y
  have h₀ : Flow.count (L.assemble y).val.2 = 0 := sum_eq_zero fun i _ => hp i
  have hL : Mark.Agrees e.L K z := by rw [he]; exact Grade.law_agrees K z
  rw [Visit.test,Slot.pairing_point,F.put_slice,e.reads,Calibration.High.weight,
    Flow.count_join,h₀,add_zero,e.b.state_eq e.L e.D e.printed hv'.1 hv'.2,
    hL _ (e.b.interior e.L e.D h.fit hv'.1),
    (hf.apart y).state h.fit P.property.1 (L.assemble y).property.1,
    e.b.plain e.L e.D h.fit (L.assemble y).property.1 hp,map_mul,marked,
    mul_smul_comm,map_smul,smul_eq_mul,encoded]
  rw [mul_comm (Mark.encode z (e.b.state e.L e.D F P.val))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Optic
end
