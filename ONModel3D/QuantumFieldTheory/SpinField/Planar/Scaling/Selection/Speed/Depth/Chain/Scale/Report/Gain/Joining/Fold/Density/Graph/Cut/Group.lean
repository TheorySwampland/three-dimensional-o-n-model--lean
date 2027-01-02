module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Cut.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Cut.Total

/-! Orient each cut towards one point. The root terms telescope along
the path to that point. Only the opposite side of each wall varies
in its edge term. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Seam

open Finset Cut Network Diagram WordJet
open scoped Classical

variable {α β κ : Type} [Fintype κ] {s : Shape}
    (S : Scheme s α β κ) (a b : ℝ) (x : Data s) (E : Branch s → Program α β)
    (u v : Slot α β → Direction) (inside : Chain s → ℕ → Bool)

def selected :=
  root u v (S.program a b x) + ∑ i : Chain s, ∑ l ∈ range (s.2.2 i+1),
    change u v (S.wall i l) (upper S E i l) (lower S a b x i l) (inside i l)

variable {S a b x E}

theorem Routed.grouped (h : Routed S a b x E) (hx : Valid a b x)
    (ha : 1 < a) (hb : a^2 < b) (hw : ∀ i l, Plain (S.wall i l)) :
    variation (S.program a b x) u v = selected S a b x E u v inside +
      ∑ i : Chain s, ∑ l ∈ range (s.2.2 i+1),
        side u v (S.wall i l) (upper S E i l) (lower S a b x i l) (inside i l) := by
  rw [h.total u v hx ha hb hw,selected,add_assoc,← sum_add_distrib]
  refine congrArg (_ + ·) (sum_congr rfl fun i _ => ?_)
  rw [← sum_add_distrib]
  exact sum_congr rfl fun l _ => oriented ..

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Seam
end
