module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Step.Telescope

/-! The analytic update and the private update have identical readings
on every remote diagram, including diagrams with old marks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Step

open MeasureTheory Network Network.Flow Finset Critical
open Slot (Mass Room Local pairing)
open Report (colors)
open Initial.Window (shrink)
open scoped Classical

variable {κ A Θ : Type} [Fintype A] [Fintype Θ] {F : Network.Flow.Frame κ}
    {u Δ σ γ : ℝ} {m : ℕ} {η : Wide} {o : F.Tables} {h : Room F u η γ}
    (S : Report.Step F u Δ σ m A Θ) {Y : A → Mass F u}
    (hw : S.η = η) (hR : 1 ≤ S.clearance)
    (hi : Place.Invariant F (Network.Flow.value F.cost F.period_pos o η.width))
    (hr : Place.Substitute h o S.op)
    (hy : Mark.Orbit.project (colors S.mark Y) = colors S.mark Y)

include hw hR hi hr hy

theorem update (a : A) (l : ℕ) {O : Family} (hO : Mark.Book.Remote F O) :
    pairing h.fit.one h.upper η O o (F.slice o η.width) (shrink h l (S.update S.op.base Y a)) =
      pairing h.fit.one h.upper η O o (F.slice o η.width) (shrink h l (direct S η Y a)) := by
  rw [S.update_apply,hw,direct]
  simp only [map_sum,map_smul,smul_eq_mul]
  refine sum_congr rfl fun θ _ => sum_congr rfl fun s _ => sum_congr rfl fun j _ => ?_
  exact congrArg (S.weights.coefficient a θ s.val j * ·) (telescope S s j Y hR hi hr hy l hO)

theorem update_probe {i : Fin 2} {ψ : RealTest} {L : Table.Map (Local F u)}
    (hp : Probe h.fit.one h.upper η i o (F.slice o η.width) ψ L)
    (hf : ∀ y ∈ tsupport ⇑ψ, 1 + F.protect < ‖y‖) (l : ℕ) (a : A) :
    N.eval _ (shrink h l (S.update S.op.base Y a)) L =
      N.eval _ (shrink h l (direct S η Y a)) L := by
  rw [hp,hp]
  refine integral_congr_ae (.of_forall fun y => ?_)
  by_cases hz : y ∈ tsupport ⇑ψ
  · exact congrArg (ψ y * ·) (update S hw hR hi hr hy a l (single_remote F i (hf y hz)))
  simp only [image_eq_zero_of_notMem_tsupport hz,zero_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Step
end
