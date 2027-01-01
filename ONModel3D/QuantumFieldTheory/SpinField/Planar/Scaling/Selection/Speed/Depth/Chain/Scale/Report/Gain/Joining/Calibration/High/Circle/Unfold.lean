module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle.Iterate

/-! Match the causal recurrence against its bounded solution on
the line. The end term is a single finite-dimensional orbit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle

open Critical Network Network.Flow Network.Flow.Slot Filter
open scoped Topology Ring

variable {E V U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {A : ℕ → E →L[ℝ] E} {T : Line E →L[ℝ] Line E}
    {F : V →L[ℝ] E} {C : V →L[ℝ] V} {r : E →L[ℝ] V}

variable {P : Line V →L[ℝ] U} {S : U →L[ℝ] E} {b : E →L[ℝ] Line V}
    {Z : Line V →L[ℝ] Line V}

variable (hs : HasSum (fun j : ℕ => Line.move ((j:ℤ)+1) (A j)) T)
    (hc : IsUnit C) (hu : IsUnit (system T F C r))
    (h : Separates (system T F C r) P)
    (h₀ : IsUnit (now P (stream T F C r) S))
    (h₁ : IsUnit (previous P (stream T F C r) S))

include hs hc hu h h₀ h₁ in
theorem unfold_renewal (x : E) (n : ℕ) :
    let w := stream T F C r
    let y := S ((transfer P w S ^ n) (start P w S x))
    renewal A F C⁻¹ʳ r n x = feedback T F C r (Line.atom x) n +
      (y - feedback T F C r (Line.atom y) 0) := by
  intro w y
  have hr (v : V) : C⁻¹ʳ (C v) = v :=
    congrArg (fun M : V →L[ℝ] V => M v) (Ring.inverse_mul_cancel _ hc)
  have hd := system_delay hs F C r 1
  have hb (e : E) (i : ℤ) (hi : i ≤ 0) :
      system T F C r (w e) i = 0 := stream_before (Causal.of_sum hs) hu e hi
  have hz : ∀ i ≤ (0:ℤ), (w x - delay n (w y)) i = 0 :=
    past_difference h h₀ h₁ hd hb x n
  rw [feedback_eq,feedback_eq]
  exact matching hs hr (Z := system T F C r) rfl x y (w x) (w y) n
    (stream_eq hu x) (stream_eq hu y) hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle
end
