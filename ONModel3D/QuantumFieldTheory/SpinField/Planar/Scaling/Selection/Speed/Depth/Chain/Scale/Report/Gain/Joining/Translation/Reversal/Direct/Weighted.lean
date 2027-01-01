module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Layers

/-! Read either a retained prefix or the empty-mark test with the common ordinary denominator. -/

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

theorem Final.layers (g : Geometry m H r u δ) (he : End m H U N z t cost c)
    (hp : ∀ j < N, (U (j+1)).image (Block.index 0 m) ⊆ U (j+2))
    (hc : 0 ≤ c) (hℓ : ℓ ≤ N) (hz : z ∅ = 1)
    (hb : 0 ≤ B) (hv : 0 ≤ v) (hw : Packet.Tariff m H U (N+1) (Packet.fixed w) t v)
    (hr : ∀ i, R.parent i = Block.index 0 m) (hs : ∀ i, R.stops (i+1) = ∅)
    (hj : j ≤ N) (hd : D ⊆ labels H U (j+1))
    (hf : Final m H U t w cost B j (R.current (j+1)) D b α (N-j)) :
    Attach.Layers ℓ (N+1) (capacity H) B c v (j+1) R (actual m H U t z j D b α)
      (α * short m H U t j (R.current (j+1)) D b (ℓ/4-j)) := by
  exact hf.program g he hp hc ((Nat.div_le_self ..).trans hℓ)
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hℓ) hc))
    hz hb hv hw hr hs hj hd

theorem Final.weighted {y : ℝ} (g : Geometry m H r u δ) (he : End m H U N z t cost c)
    (hp : ∀ j < N, (U (j+1)).image (Block.index 0 m) ⊆ U (j+2))
    (hy : 1 ≤ y) (hy₁ : y ≤ exp (c*N)) (hz : z ∅ = 1)
    (hb : 0 ≤ B) (hv : 0 ≤ v) (hw : Packet.Tariff m H U (N+1) (Packet.fixed w) t v)
    (hr : ∀ i, R.parent i = Block.index 0 m) (hs : ∀ i, R.stops (i+1) = ∅)
    (hj : j ≤ N) (hd : D ⊆ labels H U (j+1))
    (hf : Final m H U t w cost B j (R.current (j+1)) D b α (N-j)) :
    Attach.Layers 1 (N+1) (capacity H) B (Real.log y) v (j+1) R (actual m H U t z j D b α)
      (α * short m H U t j (R.current (j+1)) D b (1/4-j)) := by
  refine Final.program g he hp (Real.log_nonneg hy) (by omega) ?_ hz hb hv hw hr hs hj hd hf
  rw [Nat.cast_one,mul_one,Real.exp_log (zero_lt_one.trans_le hy)]
  exact hy₁

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct
end
