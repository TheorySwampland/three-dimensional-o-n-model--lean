module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Layers

/-! Keep only the empty history at every positive layer. At the final layer use the actual terminal decay to pay the common amplification. -/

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

open Translation.Packet (scale weight branches remainder nextMark capacity advance)
variable {α : ℂ}

variable {cost : Finset Site → ℝ}

set_option maxHeartbeats 800000 in
theorem Final.weighted {y : ℝ} (g : Geometry m H r u δ) (he : End m H U N z t cost c)
    (hp : ∀ j < N, (U (j+1)).image (Block.index 0 m) ⊆ U (j+2))
    (hl : Legal m H U N z t) (hy : 1 ≤ y) (hy₁ : y ≤ exp (c*N)) (hz : z ∅ = 1)
    (hb : 0 ≤ B) (hv : 0 ≤ v) (hw : Packet.Tariff m H U (N+1) (Packet.fixed w) t v)
    (hr : ∀ i, R.parent i = Block.index 0 m) (hs : ∀ i, R.stops (i+1) = ∅)
    (hj : j ≤ N) (hd : D ⊆ labels H U (j+1))
    (hf : Final m H U t z w cost B j (R.current (j+1)) D b α (N-j)) :
    Attach.Layers 1 (N+1) (capacity H) B (Real.log y) v (j+1) R (actual m H U t z j D b α)
      (α * short m H U t z j (R.current (j+1)) D b (1/4-j)) := by
  induction hj using Nat.decreasingInduction generalizing R D b α with
  | self =>
    rw [Nat.sub_self] at hf
    have hs : ∑ X ∈ labels H U (N+1), exp (Real.log y*(1:ℕ))*cost X ≤ Real.log (3/2) := by
      rw [Nat.cast_one,mul_one,Real.exp_log (zero_lt_one.trans_le hy)]
      exact (sum_le_sum fun X _ => mul_le_mul_of_nonneg_right hy₁ (he.nonneg X)).trans he.small
    have ht : α * b ∅ = scaled α (Packet.restore t b) ∅ := by simp [scaled,Packet.restore,size]
    rw [show 1/4-N = 0 by omega,short,ht,actual]
    exact Packet.finish (Real.log_nonneg hy) he.nonneg hd hs (rise_empty g.positive.le hz N)
      he.bound (by rw [Final] at hf; exact hf)
  | of_succ i hi ih =>
    have hs₁ : ∀ X ∈ labels H U (i+1), Connected H X :=
      fun _ => Packet.piece_connected g.positive.le
    have hs₂ : ∀ X ∈ labels H U (i+2), Connected H X :=
      fun _ => Packet.piece_connected g.positive.le
    have hn : ∀ X, w (i+1) X ≠ 0 := hw.positive (i+1)
    obtain ⟨a,K,hK,ha,hk,hcost⟩ := hw.atStep (i+1) (by omega) (by omega)
    have hstep := scaled_ratio g.positive.le (hl i hi) hd b α
    rw [actual,labels,hstep,← retained g.positive.le hn]
    rw [show N-i = N-(i+1)+1 by omega,Final] at hf
    refine Packet.layer (priced_branch hs₁ hn) (rise_transfer g.positive.le i) g
      (Packet.first_includes m H (hp i hi)) hs₁ hs₂ Subset.rfl
      (filter_subset ..) (Nat.succ_lt_succ hi) le_rfl hb hv hK ha hk hcost _ ?_
    intro V hV hp'
    have hh := hf V (mem_filter.mpr ⟨hV,hp'⟩)
    have heq := Packet.advance_eq (hr (i+1)) (hs (i+1)) V
    have ht := ih (R := Packet.advance R (i+1) m V) (b := descend m H U t z i D b V)
      (α := α * (Packet.scale (w (i+1)) V)⁻¹) hr hs (D := remainder m H U (i+1)
      (R.current (i+1)) V) (filter_subset ..)
    rw [heq] at ht
    exact ht hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal
end
