module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Pass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Kernel

/-! A linear exterior reading commutes with the triangular scalar inverse and the complete ordinary packet transfer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final

open Finset
open scoped Classical

open Translation.Reversal (divide recover recurrence Regular marginal convolution pressure diagonal)

variable {E F G : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    [AddCommGroup G] [Module ℂ G]
    {t : ℂ} {a : Finset Site → ℂ}
    {X Y A B : Finset Site}

open Acceleration.Register (support lattice size mem_support apart_iff)
open Translation.Reversal (gas split_packet split_support support_split table normalizedPacket)
open Translation.Packet (Reading)

variable {D V P : Finset (Finset Site)} {H : ℝ}

open Acceleration.Register (Geometry output title_singleton mem_output)
open Stress.Fixed.Construction.Mesh.Root.Block (index)
open Translation.Packet (packets mem_packets labels remaining seedRegister outside)
open Translation.Vacuum (pieces distant)

variable {m : ℕ} {r u δ : ℝ} {Z M W : Finset Site} {T S : Finset (Finset Site)}

open Translation.Reversal (child)
open Translation.Packet (Choice assemble within assembled assemble_output disjoint_choice)

variable {l : Finset Site → E} {o : Finset Site → F} {z b : Reading}
    (J : E →ₗ[ℂ] F →ₗ[ℂ] ℂ)

theorem apply_divide (L : E →ₗ[ℂ] F) (t : ℂ) (a : Finset Site → ℂ)
    (f : Finset Site → E) (X : Finset Site) :
    L (divide t a f X) = divide t a (fun Y => L (f Y)) X := by
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    rw [recurrence,recurrence t a (fun Y => L (f Y)),map_smul,map_sub,map_sum]
    refine congrArg (_ • ·) (congrArg (_ - ·) (sum_congr rfl fun Y hY => ?_))
    rw [map_smul,ih _ (mem_ssubsets.mp hY)]

theorem apply_raised (L : E →ₗ[ℂ] F) (m : ℕ) (H : ℝ) (Z : Finset Site)
    (t : ℂ) (z : Reading) (f : Finset Site → E) (T : Finset (Finset Site)) :
    L (raised m H Z t z f T) = raised m H Z t z (fun Y => L (f Y)) T := by
  simp only [raised,map_sum,map_smul,apply_divide]

abbrev Word := Finset Site → ℂ

def plug : Word →ₗ[ℂ] (Word →ₗ[ℂ] ℂ) →ₗ[ℂ] ℂ :=
  (LinearMap.id : Module.End ℂ (Word →ₗ[ℂ] ℂ)).flip

def trace (H : ℝ) (b : Reading) (A B : Finset Site) := table H b (A ∪ B)

def ordinary (m : ℕ) (H : ℝ) (Z : Finset Site) (t : ℂ) (z b : Reading) (A : Finset Site) :
    Reading := raised m H Z t z (trace H b A)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final
end
