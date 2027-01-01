module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Retained
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Execute
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Window
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The retained prefix is analytic. The common normalized top price pays for every higher activation in the original experiment. -/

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

open Translation.Packet (capacity)
variable {κ C : ℝ} {G L : ℂ → Finset Site → ℂ}

variable {cost : Finset Site → ℝ}
    {h : Program m H U N Z M F G L w s κ C B c}

variable {T : ℕ → Tilt A} {K η ρ : ℝ} {a i : ℕ}

theorem Program.cut (h : Program m H U N Z M F G L w s κ C B c)
    (geo : Geometry m H r u δ) (hc : 0 ≤ c) (hc' : c ≤ Real.log 2/4) (hb : 0 ≤ B)
    (hℓ : ℓ ≤ N) : Cut s B c ℓ 0 (Z.mean ∅ F) (kept m H h.nonneg U ℓ Z M G L) := by
  refine ⟨fun t ht => (h.analytic_kept hℓ t ht).differentiableAt.differentiableWithinAt,?_⟩
  intro t ht
  have hh := (mul_pos (Real.exp_pos _) h.first).le.trans h.cost
  have hs : ‖t‖ ≤ s := (show ‖t‖ < s by simpa using ht).le
  have hv := mul_nonneg hh (norm_nonneg t)
  have he : 2*capacity H*(C*‖t‖) ≤ 1 := by
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans h.small
  refine ⟨_,_,?_,(h.layers geo hc hb hℓ ht).start hc' hv he (Packet.seed_count m (N+1) M)⟩
  rw [Nat.cast_zero,zero_add,mul_one]
  refine (mul_le_mul_of_nonneg_right (Attach.sumRate_le hv _ _) (Nat.cast_nonneg _)).trans ?_
  exact le_trans (le_of_eq (by ring : 2*capacity H*(C*‖t‖)*(M.card:ℝ) =
    2*capacity H*C*(M.card:ℝ)*‖t‖)) (mul_le_mul_of_nonneg_right h.budget (norm_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal
end
