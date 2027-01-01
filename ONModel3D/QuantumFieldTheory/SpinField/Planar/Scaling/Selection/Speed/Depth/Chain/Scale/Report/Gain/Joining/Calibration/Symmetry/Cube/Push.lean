module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.Value
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.Swap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.Mass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Turn

/-! The signs on the child and on the parent exterior multiply.
After taking the signed pushforward only the exterior sign remains. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube

open Network Network.Flow
open Recovery.Letter.Restart.Symmetry (Group3 Signed)
open Slot (Local Mass Room point)
open Mark.Orbit (polarity abs_polarity)
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Recovery.Full (polarity_join)

variable {κ : Type} {F : Frame κ} {u γ : ℝ} {η : Wide}
    (h : Room F u η γ) (o : F.Tables)
    (hp : Preserves F (Flow.value F.cost F.period_pos o η.width)) (g : Group3)

theorem family_join (v w : Family) : family g (join v w) = join (family g v) (family g w) := by
  refine Sigma.ext rfl (heq_of_eq (funext fun i => ?_))
  change item g (Fin.append v.2 w.2 i) =
    Fin.append (item g ∘ v.2) (item g ∘ w.2) i
  cases i using Fin.addCases <;> simp

theorem family_cancel (w : Family) : family g (family g⁻¹ w) = w := by
  refine Sigma.ext rfl (heq_of_eq (funext fun i => ?_))
  change item g (item g⁻¹ (w.2 i)) = _
  rw [item_mul,mul_inv_cancel,item_one]

theorem square (s : Signed (Fin 2)) (w : Family) : polarity s w * polarity s w = 1 := by
  rw [← sq,← sq_abs,abs_polarity,one_pow]

theorem tested_push {e : Mass F u → ℝ} (ht : Initial.Tested e) :
    Initial.Tested (fun x => e (push g x)) := by
  obtain ⟨f,hf⟩ := ht
  exact ⟨pull g f,fun x => hf (push g x)⟩

theorem tested_scale {e : Mass F u → ℝ} (ht : Initial.Tested e) (a : ℝ) :
    Initial.Tested (fun x => a * e x) := by
  obtain ⟨f,hf⟩ := ht
  exact ⟨a • f,fun x => by dsimp only; rw [hf,map_smul,smul_eq_mul]⟩

include hp

theorem probe_push {O : Family} (ho : Cover F u O) (V : Mass F u) :
    probe h o O V = polarity g.2 O * probe h o (family g O) (push g V) := by
  have ht (v : Family) : Initial.Tested (probe h o v) := ⟨_,fun _ => rfl⟩
  refine congrFun ((ht O).ext_point η
    (tested_scale (tested_push g (ht (family g O))) (polarity g.2 O)) ?_) V
  intro w
  obtain ⟨he,hs⟩ := ho.join h.fit.one w
  rw [push_point,map_smul,smul_eq_mul,probe,probe,Slot.pairing_point,Slot.pairing_point,
    F.put_slice,hp g _ he hs,family_join,polarity_join,mul_assoc]
  rfl

variable {h o}

theorem Same.push {x y : Mass F u} (hs : Same h o x y) :
    Same h o (Cube.push g x) (Cube.push g y) := by
  intro O ho
  have hx := probe_push h o hp g (ho.turn g⁻¹) x
  have hy := probe_push h o hp g (ho.turn g⁻¹) y
  rw [family_cancel,hs _ (ho.turn g⁻¹)] at hx
  rw [family_cancel] at hy
  exact mul_left_cancel₀ (abs_pos.mp (by rw [abs_polarity]; exact one_pos)) (hx.symm.trans hy)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube
end
