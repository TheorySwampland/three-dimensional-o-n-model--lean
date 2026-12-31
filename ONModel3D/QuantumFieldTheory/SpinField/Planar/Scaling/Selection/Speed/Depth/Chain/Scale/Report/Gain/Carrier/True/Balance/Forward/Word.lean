module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Forward.Scene
import Mathlib.Tactic.Positivity

/-! Produce the finite corrected update directly from adjacent calibrated sources and simultaneous physical separation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset MeasureTheory UniqueCFT.Report Reference NonGaussian
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (combine le_combine)
open Tier (Route)
open Meet.Taylor (table loss logChange)
open Meet.Reading (Hilbert positive)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Real (exp)
open Critical.Cut (box_subset)
open scoped Classical

variable {U A : Type} [Fintype U] [Fintype A]
    [MeasurableSpace U] [MeasurableSingletonClass U] [Nonempty U]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {P : Precision} {s N k m a I t j n l : ℕ}
    {K : Channel (width m) A} {hc : Meet.Mixing.Interior K} {J : Word A m → Law U}
    {b : U → A} {G : Book (Word A m) U} {μ : Schedule} {r : Route A (Word A m)}
    {p q p' q' : Letters A} {hp : ∀ S x, 0 < entries p S x} {hq : ∀ S x, 0 < entries q S x}
    {hp' : ∀ S x, 0 < entries p' S x} {hq' : ∀ S x, 0 < entries q' S x}
    {κ y d D c C L e : ℝ}
open Recovery.Letter.Restart.Symmetry (Group3)
open Spin.Drive (Adjacent)
open Feedback (summed)
open Tier (Slim)
variable {β : Group3 →* Equiv.Perm A} {f f' g g' H : ∀ r, Word A r → ℝ}
    {T b₀ : ℝ} {Z : Hilbert q'}
open Selection.Speed.Depth.Radial.Magnetic.Actual.Update
open Recovery.Letter (Sensor)
variable {δ : ℝ} {L₀ : ℕ} {R : Sensor (Word A m) 0 L₀} {u : ℕ}

set_option maxHeartbeats 600000 in
theorem Scene.finite
    (h : Scene P κ y d D e b₀ u a t m k j I s n l N r.length (Fintype.card (Word A m × U)))
    (hκ : 0 < κ) (hD : 0 ≤ D) (he : 0 < e) (hb : 0 < b₀)
    (hp : Adjacent β K hκ μ r I d D p p' f f') (hq : Adjacent β K hκ μ r I d D q q' g g')
    (tr : Track A r J b G) (hr : r.kernel = Meet.Terminal.rule hc 0)
    (hcap : ∀ i ≤ N, ∀ x W S, |G (box i) (blockTable p (positive hp.base.lower hκ) m i) x W S| ≤ P.H)
    (hdis : distance (2*((t+2)*j)) a p q ≤ y)
    (hH : Decays q (2*I) e y H)
    (hZ : Couple.Shifts hq.base.homogeneous (2*I) b₀ (y^(-(u:ℝ)))
      (summed q (Relative.variation p q (Tier.average β f) (Tier.average β g))-summed q H))
    (hv : r.Valid R δ)
    (hb' : StageBand P (Tier.duo R J) δ
      (tape (blockTable q (positive hq.base.lower hκ) m N) J) k (t+1) s)
    (ho : Display (blockTable q (positive hq.base.lower hκ) m) J b (positive hq.top.lower hκ) c C)
    (hc₀ : 0 < c) (hC : 0 ≤ C) (hcost : C*exp (-(c*s)) ≤ P.E^(2^(t+1)*k)) :
    Turn P hq.top.homogeneous (positive hq.top.lower hκ) k N (24*(t+2)+51+r.length)
      ((Hilbert.tests q').expand (box N)
        (updateWord μ r (blockTable p (positive hp.base.lower hκ) m N) (placed (localBlock P m s f) N 0) -
         updateWord μ r (blockTable q (positive hq.base.lower hκ) m N) (placed (localBlock P m s f) N 0)) -
        ∑ i ∈ Ico 1 (t+1), (Hilbert.tests q').expand (box N)
          (potential hc (positive hq.base.lower hκ) N i H)) := by
  have hj : 0 < j := by have := h.enough.order; omega
  have hw := h.word.size
  have hs := h.plan.large
  have h₀ := h.start
  have h₁ := h.low
  have h₂ := h.annuli
  have hl := h.word.floor _ le_rfl
  have hu := h.room.size_bound hw
  have hi := h.enough.extra
  have hf := log_bulk h.enough h.room hw hl hκ (positive hp.base.lower hκ)
    hp.base.homogeneous hp.base.lower hp.base.calibrated
  obtain ⟨ha,hL,_⟩ := h.word.block hκ hp.base.lower hq.base.lower hj hdis
  have hx := h.relay hκ hD hp hq tr hcap hdis
  have ht := h.word.history hκ hp.base.lower hq.base.lower hj hdis J
  have hE := h.boundary hκ he hb hp hq hdis hH hZ
  have hc' : C*exp (-(c*s)) ≤ P.E^k := hcost.trans
    (pow_le_pow_of_le_one P.positive.le P.small (Nat.le_mul_of_pos_left _ (by positivity)))
  have hF := ho.frame hc₀ hC hcost h.plan
  have hA := ho.annuli hc₀ hC hs hc' (t+1) N
  exact hx.finite hr hq.base.homogeneous hq.top.homogeneous (by omega) (by omega) h.high
    (hf.transfer hj hu.2.1 ha) hF h.budget h.order hE ht hL hv hb' h.alphabet hA hw h.room h.annuli
    (by unfold Ring.cover; omega) he h.small (hH.mono (by omega) le_rfl le_rfl) h.energy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
