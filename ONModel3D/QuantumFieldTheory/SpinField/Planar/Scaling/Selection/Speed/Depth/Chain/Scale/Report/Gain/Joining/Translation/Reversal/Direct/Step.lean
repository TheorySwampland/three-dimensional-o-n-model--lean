module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Short
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Average.Layer

/-! Pass one measured layer straight through the masked transfer. -/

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

open Attach (Layers)

theorem step (g : Geometry m H r u δ)
    (hp : (U (j+1)).image (Block.index 0 m) ⊆ U (j+2))
    (hd : D ⊆ labels H U (j+1)) (hj : j < N) (hb : 0 ≤ B) (hv : 0 ≤ v)
    (hw : Packet.Tariff m H U (N+1) (Packet.fixed w) t v)
    (more : ∀ V ∈ branches m H (labels H U (j+1)) (R.current (j+1)),
      Layers ℓ (N+1) (capacity H) B c v (j+2) (Draw.advanceRegister R (j+1) m V)
        (actual m H U t z (j+1) (remainder m H U (j+1) (R.current (j+1)) V)
          (descend m H U t j D b V) (α*(Packet.scale (w (j+1)) V.1)⁻¹))
        (tail m H U t ℓ j (R.current (j+1)) D b (w (j+1)) α V)) :
    Layers ℓ (N+1) (capacity H) B c v (j+1) R (actual m H U t z j D b α)
      (α * short m H U t j (R.current (j+1)) D b (ℓ/4-j)) := by
  have hn : ∀ X, w (j+1) X ≠ 0 := hw.positive (j+1)
  obtain ⟨a,K,hK,ha,hk,hcost⟩ := hw.atStep (j+1) (by omega) (by omega)
  rw [actual,labels,ratio g (Average.includes hp) (fun _ => Packet.piece_connected g.positive.le)
    hd hn (R.current (j+1)),← retained hn]
  exact Average.layer g.positive.le (fun _ => Packet.piece_connected g.positive.le)
    (Nat.succ_lt_succ hj) hb hv hK ha hk hcost more

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct
end
