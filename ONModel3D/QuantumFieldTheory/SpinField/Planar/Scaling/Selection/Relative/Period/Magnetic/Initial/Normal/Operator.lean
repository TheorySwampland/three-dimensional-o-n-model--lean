module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Normal.Positive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Replacement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Orbit.Read

/-! The entire replacement has an adjoint on bounded Borel tests.
In particular the equality on projected atoms determines the
replacement of a projected continuous initial measure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Normal

open Network Network.Flow Finset BoundedContinuousFunction
open Slot (Mass Local Line Room)
open Slot.Line (atom atom_apply move move_apply)
open Mark.Orbit (project eval_project)
open Recovery.Letter.Restart.Symmetry (Signed)
open scoped Classical

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {F : Frame κ} {u γ : ℝ} {η : Wide}
    (h : Room F u η γ) (p : Slot.Placement F u) (o : F.Tables) (z : Table.Map F.Tone)
local notation "W" => Mass F u

theorem residual (n : ℕ) (L : Table.Map (Local F u)) :
    Tested (fun M => N.eval _ (h.residual p o n z M) L) := by
  let H := ((N.eval (Local F u)).flip L).comp (evalCLM ℝ (n:ℤ))
  let X := (move 0 (p.column η)).comp (Slot.inverse o η γ z)
  have hr := feed h o z (H.comp (h.positive.comp X))
  have ha : Tested (fun M : W => N.eval _ (atom M (n:ℤ)) L) := by
    by_cases hn : (n:ℤ) = 0
    · exact ⟨L,fun M => by simp only [atom_apply,ite_eq_left hn]⟩
    exact ⟨0,fun M => by simp only [atom_apply,ite_eq_right hn,map_zero,_root_.zero_apply]⟩
  have ht := ((ha.add (entry h (n:ℤ) L)).add hr).mul ((γ⁻¹)^n)
  simp only [Slot.Room.residual,Slot.extract_apply,Slot.Room.kernel,
    _root_.add_apply,_root_.smul_apply,one_apply_eq_self,map_add,map_smul,smul_eq_mul]
  simp only [mul_add] at ht
  exact ht

variable (x : Mass F u → Fin 2 → Mass F u)
    (hx : ∀ (i : Fin 2) (L : Table.Map (Local F u)), Tested (fun M : Mass F u => N.eval _ (x M i) L))

include hx in
theorem first (k : ℕ) : Tested (fun M => h.first p o k z (x M)) := by
  simp only [Slot.Room.first_apply]
  refine Tested.mul (Tested.sum _ (P := fun i M => h.probe o k i z
    (x M i - h.residual p o 0 z (x M i))) ?_) _
  intro i
  let L := Slot.readAt h.fit.one h.upper η (Slot.Room.far F k i) o z
  obtain ⟨P,hP⟩ := residual h p o z 0 L
  obtain ⟨V,hV⟩ := (hx i L).sub (hx i P)
  refine ⟨V,fun M => ?_⟩
  change N.eval _ (x M i - h.residual p o 0 z (x M i)) L = _
  dsimp only at hP
  rw [map_sub,_root_.sub_apply,hP]
  exact hV M

include hx in
theorem replacement (k n : ℕ) (i : Fin 2) (L : Table.Map (Local F u)) :
    Tested (fun M => N.eval _ (h.replacement p o k n i z (x M)) L) := by
  obtain ⟨P,hP⟩ := residual h p o z n L
  simp only [Slot.Room.replacement_apply,map_smul,map_add,_root_.smul_apply,_root_.add_apply,
    smul_eq_mul,hP]
  have ht := first h p o z x hx k
  simp_rw [mul_comm _ (N.eval _ (h.phi p o i z) L)]
  exact ((ht.mul _).mul _).add (hx i P)

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem projected (j i : Fin 2) (L : Table.Map (Local F u)) :
    Tested (fun M : W => N.eval _ (project (Pi.single j M) i) L) := by
  simp only [eval_project]
  refine Tested.mul (Tested.sum _ (P := fun (g : Signed (Fin 2)) M => g.sign i *
    N.eval _ ((Pi.single j M : Fin 2 → W) (g.perm i)) (Mark.Orbit.pull g⁻¹ L)) ?_) _
  intro g
  by_cases he : g.perm i = j
  · simp only [he,Pi.single_eq_same]
    exact Tested.mul (show Tested (fun M => N.eval _ M (Mark.Orbit.pull g⁻¹ L)) from
      ⟨_,fun _ => rfl⟩) _
  simp only [Pi.single_eq_of_ne he,map_zero,_root_.zero_apply,mul_zero]
  exact Tested.zero

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Normal
end
