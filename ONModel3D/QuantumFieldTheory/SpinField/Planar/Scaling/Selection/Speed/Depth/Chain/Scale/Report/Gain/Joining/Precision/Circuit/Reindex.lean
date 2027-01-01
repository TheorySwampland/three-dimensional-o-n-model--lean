module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Inverse

/-! The two orders of summing over marked inputs and vacant corrections agree with their full probabilities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit

open Finset Acceleration Turn
open Draw (Marked Mark markedPackets mem_markedPackets Agrees output)
open Register (Geometry Packet)
open Stress.Fixed.Construction.Mesh.Root
open Lift (marker marked_only supplement)
open scoped Classical

variable {H r u δ : ℝ} {m : ℕ} {M A : Finset Site}
    {V D S : Finset (Finset Site)} {p q : Marked}

variable {E : Type} [AddCommMonoid E] [SMul ℝ E]

theorem reindex (g : Geometry m H r u δ) (he : ∀ y ∈ M, marker m y ∈ S)
    (f : Free → E) :
    ∑ b ∈ free m H S M, Draw.price b.1.1 • f b =
      ∑ a ∈ chosen m H S M, Draw.price a.1.1 • f (pull m a) := by
  refine sum_bij' (fun b _ => addFree m b) (fun a _ => pull m a)
    (fun _ => addFree_mem g he) (fun _ => pull_mem) (fun _ => pull_addFree)
    (fun _ => addFree_pull) ?_
  intro b hb
  rw [pull_addFree hb]
  have hd : Disjoint b.2 (output m b.1.2) :=
    disjoint_left.mpr fun _ hy => (mem_sdiff.mp ((mem_free.mp hb).2 hy)).2
  exact congrArg (· • f b) (complete_price hd).symm

theorem vacancy_sum (g : Geometry m H r u δ) (he : ∀ y ∈ M, marker m y ∈ S)
    (f : Marked → Finset Site → E) :
    ∑ p ∈ markedPackets H S, ∑ A ∈ (M \ output m p.2).powerset, Draw.price p.1 • f p A =
      ∑ p ∈ markedPackets H S, ∑ V ∈ p.1.powerset with Vacancy m M p.2 V,
        Draw.price p.1 • f (Draw.part p V) (Register.output m (p.1 \ V)) := by
  have hh := reindex g he (fun b => f b.1 b.2)
  rw [free,chosen,sum_sigma,sum_sigma] at hh
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit
end
