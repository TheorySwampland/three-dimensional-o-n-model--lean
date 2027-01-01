module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Start.Bit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Orbit.Reader
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Reading.Sheet


/-! The two single-leg atoms transform by the same signed
permutation as the marks on the alphabet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Start

open Network Network.Flow Filter Finset
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter
open Restart.Symmetry (Signed Group3 bits)
open Flow.Slot (Room Mass point scale)
open Mark.Orbit (turn polarity push push_point)
open Initial.Window (reduced shrink)
open Letter.Packet.Field.Radial (System)
open MeasureTheory Critical
open scoped Topology Classical

variable {κ A : Type} [Fintype A] {F : Network.Flow.Frame κ} {u q Δ σ γ : ℝ} {η : Wide}
    {Q : FieldLaw 2} {B : ℕ} {R : Report.Replacement F u Δ σ}
    (h : Room F u η γ) (p : Flow.Slot.Placement F u)
    (ρ : Group3 →* Equiv.Perm A)
local notation "Λ" => (A × Tag.Bits)
local notation "G" => Signed (Fin 2)
local notation "W" => Mass F u


def spin (Δ : ℝ) (i : Fin 2) : Mass F u :=
  F.ends.unit.val^(-Δ) • point η (h.centerLeg p i)

theorem push_spin (g : G) (i : Fin 2) :
    push g (spin h p Δ i) = g.sign i • spin h p Δ (g.perm i) := by
  have he : turn g (h.centerLeg p i) = h.centerLeg p (g.perm i) := rfl
  have hs : polarity g (h.centerLeg p i).val = g.sign i := by
    change (∏ _ : Fin 1, g.sign i) = _
    rw [Fin.prod_univ_one]
  rw [spin,map_smul,push_point,hs,he,smul_comm]
  rfl

theorem fixed (Δ : ℝ) : Mark.Orbit.project (spin h p Δ) = spin h p Δ := by
  have he (g : G) : Mark.Orbit.action g (spin h p Δ) = spin h p Δ := by
    funext i
    rw [Mark.Orbit.action_apply,push_spin,smul_smul,← Mark.Orbit.sign_mul,inv_mul_cancel]
    change (1:ℝ) • spin h p Δ (g.perm.symm (g.perm i)) = _
    rw [one_smul,Equiv.symm_apply_apply]
  rw [Mark.Orbit.project_apply]
  simp_rw [he]
  exact Initial.Orbit.mean _

def initial (a Δ : ℝ) : Λ → W := seed a (Report.vacuum F u η) (spin h p Δ)

theorem equivariant (a Δ : ℝ) (g : G) :
    Initial.Orbit.action (bits ρ) g (initial (A := A) h p a Δ) = initial h p a Δ := by
  funext w
  have hm (i : Fin 2) : Tag.mark i (bits ρ (1,g) w) =
      (g⁻¹).sign i * Tag.mark ((g⁻¹).perm i) w := by
    have he : (bits ρ (1,g⁻¹)).symm = bits ρ (1,g) := by
      rw [← Equiv.Perm.inv_def,← map_inv]
      simp
    rw [← he]
    exact Restart.Symmetry.mark (ρ (1,g⁻¹)) (g⁻¹) i w
  rw [Initial.Orbit.action_apply,initial,seed,map_smul,map_add,Initial.Orbit.vacuum,map_smul,map_sum]
  refine congrArg (_ • ·) (congrArg (_ + ·) (congrArg (a • ·) ?_))
  exact Fintype.sum_equiv (g⁻¹).perm _ _ fun i => by
    rw [hm,map_smul,push_spin,smul_smul,mul_right_comm,← sq,Signed.sign_sq,one_mul]

theorem project (a Δ : ℝ) :
    Initial.Orbit.project (bits ρ) (initial (A := A) h p a Δ) = initial h p a Δ := by
  rw [Initial.Orbit.project_apply]
  simp_rw [equivariant]
  exact Initial.Orbit.mean _

theorem colors [Nonempty A] (a Δ : ℝ) :
    Report.colors Tag.mark (initial (A := A) h p a Δ) = a • spin h p Δ := by
  funext i
  rw [Report.colors_apply]
  exact color _ _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Start
end
