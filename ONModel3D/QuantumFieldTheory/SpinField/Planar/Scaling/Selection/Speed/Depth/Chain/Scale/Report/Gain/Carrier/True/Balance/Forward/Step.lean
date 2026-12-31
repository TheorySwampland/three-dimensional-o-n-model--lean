module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Forward.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Forward.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Forward.Project
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Forward.Carry

/-! Combine the raw comparison, cubic projection and transported input correction with explicit shift and remainder costs. -/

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

open Tier (Respects average)
variable {σ τ M W H₀ : ℝ}

def forwardCost (P : Precision) (t len s N : ℕ) (σ D : ℝ) :=
  2*((2*exp (σ*s)*P.H^3 + pathCost σ N (P.H^(24*(t+2)+51+len)) + 2*D) *
    exp σ * (1-exp (-(σ/2)))⁻¹)

set_option maxHeartbeats 600000 in
theorem Scene.step
    (h : Scene P κ y d D e b₀ u a t m (2*k) j I s n l N r.length (Fintype.card (Word A m × U)))
    (hκ : 0 < κ) (hk : 2 ≤ k) (hD : 0 ≤ D) (he : 0 < e) (hb : 0 < b₀)
    (hK : Respects β K)
    (hp : Adjacent β K hκ μ r I d D p p' f f') (hq : Adjacent β K hκ μ r I d D q q' g g')
    (tr : Track A r J b G) (hr : r.kernel = Meet.Terminal.rule hc 0)
    (hcap : ∀ i ≤ N, ∀ x W S, |G (box i) (blockTable p (positive hp.base.lower hκ) m i) x W S| ≤ P.H)
    (hdis : distance (2*((t+2)*j)) a p q ≤ y)
    (hinv : Invariant β H) (hH : Decays q (2*I) e y H)
    (hZ : Couple.Shifts hq.base.homogeneous (2*I) b₀ (y^(-(u:ℝ)))
      (summed q (Relative.variation p q (average β f) (average β g))-summed q H))
    (hv : r.Valid R δ)
    (hb' : StageBand P (Tier.duo R J) δ
      (tape (blockTable q (positive hq.base.lower hκ) m N) J) (2*k) (t+1) s)
    (ho : Display (blockTable q (positive hq.base.lower hκ) m) J b (positive hq.top.lower hκ) c C)
    (hc₀ : 0 < c) (hC : 0 ≤ C) (hcost : C*exp (-(c*s)) ≤ P.E^(2^(t+1)*(2*k)))
    (hσ : 0 < σ) (hσ' : σ ≤ d) (hτ : 0 < τ) (hW : 0 < W)
    (hT : T*(1-exp (-W))⁻¹*exp (-(W*N)) ≤ P.err 1)
    (hU : flowCost d (2*D)*(1-exp (-d))⁻¹*exp (-(d*N)) ≤ P.err 1)
    (hV : Slim (positive hq.top.lower hκ) (2*k) W T
      (summed q' (Relative.variation p' q' f' g') -
        advance hq.base.homogeneous (positive hq.base.lower hκ) hq.push
          (summed q (Relative.variation p q f g))))
    (htr : Couple.Shifts hq.top.homogeneous (2*k) τ M
      (advance hq.base.homogeneous (positive hq.base.lower hκ) hq.push
        (summed q (Relative.variation p q (average β f) (average β g))-summed q H))) :
    ApproxShifts hq.top.homogeneous (positive hq.top.lower hκ) k (min (σ/2) τ)
      (forwardCost P t r.length s N σ D + 2*M) (P.err (24*(t+2)+55+r.length))
      (summed q' (Relative.variation p' q' (average β f') (average β g')) -
        advance hq.base.homogeneous (positive hq.base.lower hκ) hq.push (summed q H) -
        ∑ i ∈ Ico 1 (t+1), (Hilbert.tests q').expand (box N)
          (potential hc (positive hq.base.lower hκ) N i H)) := by
  have hl := h.enough.le
  have hj := h.cover
  have hn : s+1 ≤ N := by have := h.plan.large; have := h.start; have := h.low; omega
  have hx := h.finite hκ hD he hb hp hq tr hr hcap hdis hH hZ hv hb' ho hc₀ hC hcost
  have hy := h.enough.raw_forward h.word hκ (by omega) hj h.plan.large hn tr hr hp hq
    (fun x S => hcap N le_rfl x _ S) hdis hW hσ hσ' hT hU hV hx
  have hz := project_forward hκ hc hK (by omega : 1 ≤ k) (by omega) h.enough.rate hσ
    hp.base hp.top hq.base hq.top hq.push hinv (t+1) N hy
  exact (hz.inject htr (by omega) hτ).lower (by omega) (by omega)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
