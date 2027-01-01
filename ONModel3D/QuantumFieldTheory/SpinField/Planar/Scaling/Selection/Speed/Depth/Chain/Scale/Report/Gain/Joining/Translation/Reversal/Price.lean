module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Denominator
import Mathlib.Tactic.Positivity

/-! Only the last unmarked packet sum is compared to one. The other factors are nonzero by their own local restrictions. -/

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

open Translation.Packet (grid seedRegister firstRegister remaining)
open Attach (starts)
open Reflect.Readout (Reads)
variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {Z : Tilt A} {F : Test A} {g f : Finset Site → ℂ}

structure End (m : ℕ) (H : ℝ) (U : ℕ → Finset Site) (N : ℕ) (z : Reading)
    (t : ℂ) (cost : Finset Site → ℝ) (c : ℝ) : Prop where
  nonneg : ∀ X, 0 ≤ cost X
  small : ∑ X ∈ labels H U (N+1), exp (c*N)*cost X ≤ Real.log (3/2)
  bound : ∀ T ∈ packets H (labels H U (N+1)), T ≠ ∅ →
    ‖Packet.restore t (rise m H U z t N) T‖ ≤ ∏ X ∈ T, cost X

variable {cost : Finset Site → ℝ}

theorem End.small_at (h : End m H U N z t cost c) (hc : 0 ≤ c) (hl : ℓ ≤ N) :
    ∑ X ∈ labels H U (N+1), exp (c*ℓ)*cost X ≤ Real.log (3/2) :=
  le_trans (sum_le_sum fun X _ => mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hl) hc))
    (h.nonneg X)) h.small

omit [MeasurableSingletonClass A] in
theorem Input.nonzero (h : Input Z F t g f) (geo : Geometry m H r u δ)
    (hp : Packet.Plain m H U N Z) (hl : Legal m H U N (read g) t)
    (hc : 0 ≤ c) (he : End m H U N (read g) t cost c) : Z.partition t ≠ 0 := by
  rw [h.product geo hp hl]
  have hh : read g ∅ = 1 := by simpa [read,support] using h.empty
  exact mul_ne_zero (prod_ne_zero_iff.mpr fun j hj => hl j (mem_range.mp hj) _ Subset.rfl)
    (Packet.terminal_ne (Real.one_le_exp_iff.mpr (by positivity)) he.nonneg he.small
      (rise_empty geo.positive.le hh N) he.bound)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal
end
