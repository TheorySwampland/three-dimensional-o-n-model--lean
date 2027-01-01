module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Color.Project
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Color.Channel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Start.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Center


/-! The initial response has the common total and the two projected magnetic columns with the calibrated coefficients. -/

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

open Restart.Symmetry (Group3 bits)
open Filter Selection.Return.Local.Response
open Word (attach)
attribute [local instance] jetGroup jetSpace jetComplete

variable {v : ℝ} (h : Room F q η γ) (b : Flow.Slot.Placement F q)
    (hc : Full.Chart η P R) (hs : Full.Signs F R)
    {D : Word.Data n} (hd : SignedCost F R D)
    (Y : Fin 2 → Values n (Mass F q)) (hy : ∀ i, Contact.Reads F v R P D i (Y i))

variable {A : Type} [Fintype A] (ρ : Group3 →* Equiv.Perm A)
    (a Δ : ℝ) (T : Values n (Mass F q))

def initial (a Δ : ℝ) (T : Values n (Mass F q)) (Y : Fin 2 → Values n (Mass F q)) :
    Values n (A × Tag.Bits → Mass F q) :=
  fun j => Local.Start.seed a (T j)
    (fun i => F.ends.unit.val^(-Δ) • project Y i j)

theorem initial_sum [Nonempty A] :
    Full.Center.sum (initial (A := A) a Δ T Y) = T := by
  funext j
  rw [Full.Center.sum_apply,Finset.sum_apply]
  exact Local.Start.total _ _ _

theorem initial_coherent (ht : ∀ g, act g T = T) (j : Index n) :
    Coherent (bits ρ) (initial a Δ T Y j) := by
  intro g w
  have hm (i : Fin 2) : Tag.mark i ((bits ρ (1,g)).symm w) =
      g.sign i * Tag.mark (g.perm i) w :=
    Restart.Symmetry.mark (ρ (1,g)) g i w
  have hx : push g (T j) = T j := congrFun (ht g) j
  rw [initial,Local.Start.seed,Local.Start.seed,map_smul,map_add,hx,map_smul,map_sum]
  refine congrArg (_ • ·) (congrArg (_ + ·) (congrArg (a • ·) ?_))
  refine Fintype.sum_equiv g.perm _ _ fun i => ?_
  rw [hm,map_smul,map_smul,push_project,smul_comm (F.ends.unit.val^(-Δ)) (g.sign i),
    smul_smul,mul_right_comm,← sq,Signed.sign_sq,one_mul]

theorem physical_coherent :
    Coherent (bits ρ) (Local.Start.initial h b a Δ) :=
  (coherent_iff _).mpr (Local.Start.project h b ρ a Δ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Color
end
