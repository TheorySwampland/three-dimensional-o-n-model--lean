module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Trial

/-! Restriction of the field and row budget to a smaller panel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap

open Filter Reference Residual Update
open Reverse (Cost lift)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {s n k a : ℕ} {D : ℝ} {p : Letters A} {G : Reverse.Row A s}

theorem restricted (h : Cost p k a D G) (hs : n ≤ s) :
    Cost p k a D (G.comp (lift hs)) :=
  ⟨h.zero,fun _ hn f => h.bound _ (hn.trans hs) f⟩

local notation "Time" => ℕ × ℤ

variable {S S' : ℕ → ℕ} {f : Filter Time} {z : Time → ℝ} {q r : Time → Letters A}
    {H : Time → Layers A} {F : ∀ s : Time, Reverse.Row A (S s.1)}

set_option maxHeartbeats 1200000 in
theorem small (hs : ∀ i, S' i ≤ S i)
    (h : Budget (I := Time) (A := A) f z q r (S := fun i => S i.1)
      (fun i => Stream.pair (S := S) H F i) n k) :
    Budget (I := Time) (A := A) f z q r (S := fun i => S' i.1)
      (fun i => Stream.pair (S := S') H (crop hs F) i) n k := by
  obtain ⟨b,h⟩ := h
  refine ⟨b,fun K hK => ?_⟩
  obtain ⟨d,hd,h⟩ := h K hK
  exact ⟨d,hd,h.mono fun i hi => ⟨hi.field,restricted hi.row (hs i.1)⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap
end
