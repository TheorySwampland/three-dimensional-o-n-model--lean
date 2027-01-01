module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Program

/-! A single column in the inverse union convolution determines the response to that occupied set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal

open Reference Finset
open Acceleration.Register
open Vacuum (blocks cover)
open scoped Classical Topology


open Vacuum (pieces distant)
open Translation.Packet (Reading labels packets mem_packets total value)
open Stress.Fixed.Construction.Mesh.Root
open Shield.Frontier.Letter (Mesh Register)
open Precision.Count (Connected)
open scoped Classical Topology
open Real (exp)
open Filter Metric

variable {m j n N ℓ k p : ℕ} {H r u δ s B c v : ℝ} {t : ℂ}
    {U U' : ℕ → Finset Site} {M X W : Finset Site}
    {D S P V : Finset (Finset Site)} {z b : Reading}
    {q q' : ℂ → Reading} {w : ℕ → Finset Site → ℂ}
    {R : Register Site}

open Translation.Packet (allowance capacity weight)
open Precision.Count (constant fee fee_pos degree neighbors)
variable {L D₀ a K C κ ρ : ℝ}

variable {g : Finset Site → ℂ}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {a₀ : Finset Site → ℂ} {f : Finset Site → E} {Y Z : Finset Site}

def basis (Y Z : Finset Site) : ℂ := if Y = Z then 1 else 0

def column (t : ℂ) (a₀ : Finset Site → ℂ) (X Y : Finset Site) :=
  divide t a₀ (basis Y) X

theorem columns (t : ℂ) (a₀ : Finset Site → ℂ) (f : Finset Site → E)
    (h : X ⊆ Z) :
    divide t a₀ f X = ∑ Y ∈ Z.powerset, column t a₀ X Y • f Y := by
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    rw [recurrence]
    simp only [column,recurrence (X := X),smul_eq_mul,mul_smul,← smul_sum,sub_smul,sum_sub_distrib,
      sum_smul]
    rw [show ∑ Y ∈ Z.powerset, basis Y X • f Y = f X by
      simp only [basis,ite_smul,one_smul,zero_smul,sum_ite_eq',ite_eq_left (mem_powerset.mpr h)]]
    congr 2
    rw [sum_comm]
    exact sum_congr rfl fun Y hy => by
      rw [ih Y (mem_ssubsets.mp hy) ((mem_ssubsets.mp hy).1.trans h),smul_sum]
      rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal
end
