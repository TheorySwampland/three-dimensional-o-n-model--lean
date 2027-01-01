module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Orbit.Alphabet


/-! Choose a common invariant representative of the neutral insertion by averaging only the internal color group. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Color

open Network Network.Flow Finset Module
open Flow.Slot (Mass Room)
open Mark.Orbit (push permute polarity)
open Mark.Book (Remote)
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter
open Restart.Symmetry (Signed)
open UniqueCFT.Rigidity.Arc (Jet)
open scoped Classical Topology

variable {κ : Type} {F : Network.Flow.Frame κ} {q γ : ℝ} {η : Wide} {n : ℕ}
    {P : Probes n F q} {R : Family → Jet ℂ n}


local notation "G" => Signed (Fin 2)

def average (V : Values n (Mass F q)) : Values n (Mass F q) :=
  (Fintype.card G : ℝ)⁻¹ • ∑ g : G, fun i => push g (V i)

theorem fixed (V : Values n (Mass F q)) (g : G) (i : Index n) :
    push g (average V i) = average V i := by
  simp only [average,Pi.smul_apply,Finset.sum_apply,map_smul,map_sum,Mark.Orbit.push_mul]
  exact congrArg (_ • ·) (Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun _ => rfl)

theorem average_pair (V : Values n (Mass F q)) (T : Values n (Mass F q →L[ℝ] ℝ)) (x : Jet ℂ n)
    (hx : ∀ g : G, pair T (fun i => push g (V i)) = x) :
    pair T (average V) = x := by
  refine sub_eq_zero.mp ((Module.forall_dual_apply_eq_zero_iff ℝ _).mp fun l => ?_)
  rw [map_sub,sub_eq_zero,← probe_apply,average,map_smul,map_sum]
  simp only [probe_apply,hx,Initial.Orbit.mean]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Color
end
