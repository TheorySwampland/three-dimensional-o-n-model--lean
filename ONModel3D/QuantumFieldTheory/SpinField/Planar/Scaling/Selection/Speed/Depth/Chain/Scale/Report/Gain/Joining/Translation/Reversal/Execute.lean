module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Launch
import Mathlib.Tactic.Positivity

/-! Launch the first layer using the true mean identity and the terminal estimates on the reverse records. -/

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

theorem Program.layers (h : Program m H U N Z M F G L w s κ C B c)
    (geo : Geometry m H r u δ) (hc : 0 ≤ c) (hb : 0 ≤ B) (hℓ : ℓ ≤ N)
    (ht : t ∈ ball (0:ℂ) s) :
    Attach.Layers ℓ (N+1) (capacity H) B c (C*‖t‖) 0 (seedRegister m M)
      (Z.mean ∅ F t) (kept m H h.nonneg U ℓ Z M G L t) := by
  let R := seedRegister m M
  let f := fun W => refundAt κ W * Packet.value H (pieces (lattice H) Z.zone)
    (remaining Z h.nonneg R W)
    (Packet.restore t (read (G t))) (Packet.restore t (inserted (L t) W))
  have hx : Z.mean ∅ F t =
      ∑ W ∈ starts (grid Z.zone h.nonneg) R Z.zone, (∏ _i ∈ W, ((κ:ℂ)*t)) * f W := by
    rw [(h.start _ ht).mean_eq h.nonneg h.test R]
    exact sum_congr rfl fun W _ => (first_refund h.first W _ _).symm
  rw [hx,← retained_eq h.nonneg h.first]
  refine Attach.Layers.packed (Y := fun i => {Block.index 0 m i}) (d := fun _ => 1)
    (Nat.succ_pos _) (Packet.grid_capacity ..) (by simp) (by simp) (fun x => ?_)
    (fun W hW hw => ?_)
  · have he : exp 2 * ‖(κ:ℂ)*t‖ ≤ C * ‖t‖ := by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h.first,← mul_assoc]
      exact mul_le_mul_of_nonneg_right h.cost (norm_nonneg _)
    simp only [Nat.cast_one,mul_one,pow_zero]
    refine le_trans (le_of_eq ?_) ((Attach.single_budget Z.zone x ((κ:ℂ)*t)).trans he)
    refine sum_congr ?_ (fun _ _ => rfl)
    ext
    simp only [mem_filter,mem_singleton]
  convert h.first_layer geo hc hb hℓ ht (W := W) (mem_filter.mpr ⟨mem_powerset.mpr hW,hw⟩) using 1
  apply congrArg (Joining.Precision.Partition.next R 0)
  ext
  simp only [mem_biUnion]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal
end
