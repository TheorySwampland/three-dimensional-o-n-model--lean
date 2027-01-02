module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Arm.Price.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Bound.State

/-! For a family with finitely many items, the lengths of its
individual chains do not enter the number of extra slots needed
to transmit its observation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Limb.Match

open Network Network.Flow WordJet
open Flow.Mark (Book Space)
open QFTInfra.Foundation (Point)
open Reconcile.Endpoint (length)
open scoped Classical

variable {κ : Type} [Fintype κ] [DecidableEq κ] {F : Frame κ} {b : Book κ} {t₀ : F.Tone}
    {L : Space Direction →ₗ[Direction] Direction} {O : Multiset Flow.Mark.Leg → Prop}
    {k P : ℕ} {B Z : ℝ} {z : Point 2} {a : ℤ}
    {f : Flow.Family → Direction} {v : Flow.Family}

theorem small (h : Access t₀ b L O P z a B k Z f)
    (he : F.ends = b.ends) (hf : Fit F) (hv : Room.Proper F v)
    (hP : (v.1+2)*(1+length F) ≤ P)
    (hs : v.1 ≠ 0 → ∃ t, Measure.Scope t₀ t z a v B) :
    testNorm k 1 (observation b F L v - f v) ≤ Z := by
  obtain ⟨L',ha,hr⟩ := h v hs
  obtain ⟨hu,hv'⟩ := Measure.bounded_state he hf hv.legal ha hP
  have hx : Measure.Agrees L L' (fun _ => False) P :=
    fun w hw => ha w (hw.imp (fun h => h.elim) id)
  have hn : v.1 * (1+length F) + 0 ≤ P := by
    rw [add_zero]
    exact (Nat.mul_le_mul_right _ (Nat.le_add_right v.1 2)).trans hP
  rw [observation,hu,(hx.extend hn).read hv'] at hr
  exact hr

omit [Fintype κ] [DecidableEq κ] in
theorem inside_count (F : Frame κ) (g : Sphere) (m : ℕ) (i : Fin F.ends.count) :
    (inside F g m i).1 ≤ 1 + length F := by
  unfold inside Flow.arm
  change (Flow.ring _ m).1 + (F.ends.inner i).size ≤ _
  refine Nat.add_le_add ?_ (Reconcile.Endpoint.inner_length F i)
  cases m <;> simp [Flow.ring]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Limb.Match
end
