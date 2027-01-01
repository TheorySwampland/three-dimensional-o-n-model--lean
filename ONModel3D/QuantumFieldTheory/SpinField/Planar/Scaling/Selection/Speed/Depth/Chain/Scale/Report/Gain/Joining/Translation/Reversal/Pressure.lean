module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Scalar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Vacuum.Parent

/-! The actual logarithmic scalar of a small complex gas is shared by all observations on that layer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal

open Reference Finset
open Acceleration.Register
open Vacuum (blocks cover)
open scoped Classical Topology

variable {K E : Type} [_root_.Field K] [AddCommGroup E] [Module K E]
    {t : K} {a : Finset Site → K} {f : Finset Site → E} {X Y U : Finset Site}

open Vacuum (pieces available distant)
open Translation.Packet (packets mem_packets)
variable {H : ℝ} {D S P : Finset (Finset Site)} {b : Finset (Finset Site) → E}

open Vacuum (Local)
open Reference.Logarithm (exponential)
variable {z : Finset (Finset Site) → ℂ} {τ : ℂ}
    {rank degree : Finset Site → ℕ} {B : ℝ} {Y₀ : Type}
    {sites : Finset Site → Finset Y₀} {nb : Y₀ → Finset Y₀}

def logCharge (H : ℝ) (U : Finset Site) (rank : Finset Site → ℕ)
    (t : ℂ) (z : Finset (Finset Site) → ℂ) :=
  Reference.Logarithm.value (blocks (lattice H)) rank (charge t z) (pieces (lattice H) U)

theorem pressure_eq (hH : 0 ≤ H)
    (h : Local (blocks (lattice H)) (pieces (lattice H) U) sites nb degree B (charge τ z))
    (hr : Set.InjOn rank ↑(pieces (lattice H) U)) :
    pressure τ (scalars H z) U = Complex.exp (logCharge H U rank τ z) := by
  rw [scalar_partition hH,logCharge]
  exact (Reference.Logarithm.exponential hr h.reserve.small).symm

theorem pressure_regular (hH : 0 ≤ H)
    (h : Local (blocks (lattice H)) (pieces (lattice H) U) sites nb degree B (charge τ z)) :
    Regular τ (scalars H z) U := scalar_regular hH h.reserve.small

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal
end
