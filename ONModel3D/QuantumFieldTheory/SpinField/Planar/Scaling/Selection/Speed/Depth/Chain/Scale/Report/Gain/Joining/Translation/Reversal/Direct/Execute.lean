module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Launch
import Mathlib.Tactic.Positivity

/-! Retain a priced prefix of the measured ratio with the true ordinary partition. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct

open Reference Finset
open Acceleration.Register
open Vacuum (blocks cover)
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

open Turn
open Turn.Draw (Marked)
variable {T : Finset (Finset Site)} {v₀ : Marked}

open Translation.Packet (capacity grid seedRegister firstRegister remaining)
open Attach (starts)
variable {κ y : ℝ} {A : Type} [MeasurableSpace A]
    {Z : Tilt A} {g f : Finset Site → ℂ}

theorem Bill.layers (h : Bill m H U N Z M t g f w κ v B y)
    (geo : Geometry m H r u δ) (hc : 0 ≤ c) (hb : 0 ≤ B) (hℓ : ℓ ≤ N)
    (hy : exp (c*ℓ) ≤ y) :
    Attach.Layers ℓ (N+1) (capacity H) B c v 0 (seedRegister m M)
      (evaluate t f Z.zone / evaluate t g Z.zone) (kept m H h.nonneg U ℓ Z M f t) := by
  let R := seedRegister m M
  let a := fun W => refundAt κ W * Packet.value H (pieces (lattice H) Z.zone)
    (remaining Z h.nonneg R W)
    (Packet.restore t (read g)) (Packet.restore t (inserted f W))
  have hx : evaluate t f Z.zone / evaluate t g Z.zone =
      ∑ W ∈ starts (grid Z.zone h.nonneg) R Z.zone, (∏ _i ∈ W, ((κ:ℂ)*t)) * a W := by
    rw [organize h.nonneg Z R t f,all h.nonneg t _ g,sum_div]
    refine sum_congr rfl fun W _ => ?_
    dsimp only [a]
    rw [first_refund h.first W _ _,Packet.value,mul_div_assoc]
  rw [hx,← retained_eq h.nonneg h.first]
  refine Attach.Layers.packed (Y := fun i => {Block.index 0 m i}) (d := fun _ => 1)
    (Nat.succ_pos _) (Packet.grid_capacity ..) (by simp) (by simp) (fun x => ?_)
    (fun W hW hw => ?_)
  · have he : exp 2 * ‖(κ:ℂ)*t‖ ≤ v := by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h.first,← mul_assoc]
      exact h.cost
    simp only [Nat.cast_one,mul_one,pow_zero]
    refine le_trans (le_of_eq ?_) ((Attach.single_budget Z.zone x ((κ:ℂ)*t)).trans he)
    refine sum_congr ?_ (fun _ _ => rfl)
    ext
    simp only [mem_filter,mem_singleton]
  convert h.first_layer geo hc hb hℓ hy (W := W) (mem_filter.mpr ⟨mem_powerset.mpr hW,hw⟩) using 1
  apply congrArg (Joining.Precision.Partition.next R 0)
  ext
  simp only [mem_biUnion]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct
end
