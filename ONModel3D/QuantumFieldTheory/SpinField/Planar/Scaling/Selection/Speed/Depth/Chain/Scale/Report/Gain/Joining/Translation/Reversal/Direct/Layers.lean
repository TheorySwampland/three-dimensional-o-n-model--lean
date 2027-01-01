module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Price

/-! Iterate the sampled transfer backwards from a single charged terminal. -/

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

open Average (lift pass branches nextMark remainder)
open Translation.Packet (capacity allowance)
variable {α : ℂ} {ω : Finset Site → ℂ}

variable {cost : Finset Site → ℝ}

set_option maxHeartbeats 800000 in
theorem Final.program {c₀ : ℝ} (g : Geometry m H r u δ) (he : End m H U N z t cost c)
    (hp : ∀ j < N, (U (j+1)).image (Block.index 0 m) ⊆ U (j+2))
    (hc : 0 ≤ c₀) (hℓ : ℓ/4 ≤ N)
    (ht : exp (c₀*ℓ) ≤ exp (c*N)) (hz : z ∅ = 1)
    (hb : 0 ≤ B) (hv : 0 ≤ v) (hw : Packet.Tariff m H U (N+1) (Packet.fixed w) t v)
    (hr : ∀ i, R.parent i = Block.index 0 m) (hs : ∀ i, R.stops (i+1) = ∅)
    (hj : j ≤ N) (hd : D ⊆ labels H U (j+1))
    (hf : Final m H U t w cost B j (R.current (j+1)) D b α (N-j)) :
    Attach.Layers ℓ (N+1) (capacity H) B c₀ v (j+1) R (actual m H U t z j D b α)
      (α * short m H U t j (R.current (j+1)) D b (ℓ/4-j)) := by
  induction hj using Nat.decreasingInduction generalizing R D b α with
  | self =>
    rw [Nat.sub_self] at hf
    have hu : ∑ X ∈ labels H U (N+1), exp (c₀*ℓ)*cost X ≤ Real.log (3/2) :=
      (sum_le_sum fun X _ => mul_le_mul_of_nonneg_right ht (he.nonneg X)).trans he.small
    have ha : α * b ∅ = scaled α (Packet.restore t b) ∅ := by simp [scaled,Packet.restore,size]
    rw [Nat.sub_eq_zero_of_le hℓ,short,ha,actual]
    exact Packet.finish hc he.nonneg hd hu (rise_empty hz N) he.bound (by rw [Final] at hf; exact hf)
  | of_succ i hi ih =>
    rw [show N-i = N-(i+1)+1 by omega,Final] at hf
    refine step g (hp i hi) hd hi hb hv hw ?_
    intro V hV
    have heq := Average.advance_eq (hr (i+1)) (hs (i+1)) V
    have hh := ih (R := Draw.advanceRegister R (i+1) m V) (b := descend m H U t i D b V)
      (α := α * (Packet.scale (w (i+1)) V.1)⁻¹) hr hs
      (D := remainder m H U (i+1) (R.current (i+1)) V) (filter_subset ..)
    rw [heq] at hh
    exact hh (hf V hV)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct
end
