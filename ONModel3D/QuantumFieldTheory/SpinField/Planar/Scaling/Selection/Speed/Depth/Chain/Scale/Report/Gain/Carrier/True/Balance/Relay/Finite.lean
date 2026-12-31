module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Relay.Integrated
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Relay.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Relay.Recover

/-! Finite forward expansion of the two updates on the same word, with a bounded array of translations and a small residual. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset UniqueCFT.Report Reference StatisticalMechanics NonGaussian
open Recovery.Letter (Word)
open Tier (Route)
open Meet.Taylor (table logChange)
open Real (log exp)
open Critical.Cut (box_subset)
open scoped Classical

variable {U A : Type} [Fintype U] [Fintype A]
    [MeasurableSpace U] [MeasurableSingletonClass U] [Nonempty U]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {P : Precision} {m s n N k l j t w a : ℕ} {p : Marginals (Word A m)} {J : Word A m → Law U}
    {b : U → A} {G : Book (Word A m) U} {μ : Schedule} {r : Route A (Word A m)}
    {B d D : ℝ} {v : Site} {f g : Word (Word A m) s → ℝ}
open Meet.Reading (Hilbert)
open Selection.Speed.Depth.Radial.Magnetic.Actual.Update
variable {q' : Letters A} {hq' : ∀ S x, 0 < entries q' S x}
    {u v' : Law (Word (Word A m) N)} {E : Word (Word A m × U) N → ℝ}
    {H : ∀ i, Word A i → ℝ}
open Recovery.Letter (Sensor)
open Recovery.Layer.Band.Tree (combine le_combine)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
variable {L : ℕ} {R : Sensor (Word A m) 0 L} {δ e y : ℝ}
    {q : Letters A} {hq : ∀ S x, 0 < entries q S x}
    {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}

set_option maxHeartbeats 600000 in
theorem Relay.finite (h : Relay P μ r J b G p (blockTable q hq m) j s N)
    (hK : r.kernel = Meet.Terminal.rule hc 0)
    (hh : Homogeneous q) (hh' : Homogeneous q') (hl : s ≤ l) (hn : 8*l+l ≤ N) (hN : N ≤ 128*l)
    (hf : Bulk P (blockTable q hq m N) j (8*l) (3*l) 7 11 (logMass (p N)) f)
    (hv : FrameAt P (Ring.record hq J) (b ∘ Prod.snd) hq' k (t+1) s n (8*l) (3*l) N)
    (hu : JetBudget P (t+1)) (hj : Fibre.order (t+1) k ≤ j)
    (hD : Boundary P (blockTable q hq m N) j (3*l)
      (logChange (p N) (blockTable q hq m N)) (energyBlock P s H))
    (hjet : JetClose P t j (tape (p N) J) (Ring.record hq J N))
    (hL : ∀ x, |logChange (p N) (blockTable q hq m N) x| ≤ P.H)
    (hr : r.Valid R δ)
    (hb : StageBand P (Tier.duo R J) δ (Ring.record hq J N) k (t+1) s)
    (hx : (Fintype.card (Word A m × U):ℝ) ≤ P.H)
    (ha : Annuli P (Ring.record hq J N) (b ∘ Prod.snd) k s (t+1))
    (hw : Within P (combine N m)) (hroom : Room m s (8*l) (3*l) N)
    (hspace : 7*Ring.radius s (t+1) ≤ 3*l) (hcov : Ring.cover (t+1) s ≤ N)
    (he : 0 < e) (hy : y ≤ P.H) (hH : Decays q ((P.reserve+1)*j) e y H)
    (ht : exp (-(e*s)) ≤ P.E) :
    Turn P hh' hq' k N (24*(t+2)+51+r.length)
      ((Hilbert.tests q').expand (box N)
        (updateWord μ r (p N) (placed f N 0) - updateWord μ r (blockTable q hq m N) (placed f N 0)) -
        ∑ i ∈ Ico 1 (t+1), (Hilbert.tests q').expand (box N) (potential hc hq N i H)) := by
  obtain ⟨E,hE,h₀⟩ := (hD.to_bulk hw hroom hL J).tilt
  have hd := h₀.relax (by decide : 26 ≤ 40)
  have h₁ := h.integrated hh' hl hn hN hf hv hu hj hE hd hjet hL hr hb hx
  have hF : ∀ x, |logChange (tape (p N) J) (Ring.record hq J N) x| ≤ P.H^6 := by
    intro x
    rw [Ring.record,tape_log]
    exact (hL _).trans (by simpa only [pow_one] using P.pow_mono (by decide : 1 ≤ 6))
  have hk := hv.layout.order
  have h₂ := ha.recover hh hk hu hj h.large hspace hcov hw he hy hH ht hF
    (hD.history J) (fun x => (hE.bound hv.layout.room x).trans (P.pow_mono (by decide))) hd
  have h₃ := (hv.send N).turn_direct (hh := hh') hk h₂
  rw [← h.track.marked hK (hv.send N)]
  exact (h₁.chain h₃ hk).relax (by omega)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
