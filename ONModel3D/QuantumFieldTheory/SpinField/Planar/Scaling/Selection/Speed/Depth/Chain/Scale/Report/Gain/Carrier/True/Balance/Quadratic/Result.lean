module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Quadratic.Uniform

/-! Apply the raw estimate and projection comparison with the common
finite window and the same potential on every subword. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset UniqueCFT.Report Reference NonGaussian
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (combine)
open Tier (Route)
open Meet.Taylor (table loss)
open Meet.Reading (Hilbert positive)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Real (exp)
open Critical.Cut (box_subset)
open scoped Classical

variable {U A : Type} [Fintype U] [Fintype A]
    [MeasurableSpace U] [MeasurableSingletonClass U] [Nonempty U]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {P : Precision} {s N k m a I : ℕ}
    {K : Channel (width m) A} {hc : Meet.Mixing.Interior K} {J : Word A m → Law U}
    {b : U → A} {G : Book (Word A m) U} {μ : Schedule} {r : Route A (Word A m)}
    {p q p' q' : Letters A}
    {κ y d D c C L e : ℝ}

open Recovery.Letter.Restart.Symmetry (Group3)
open Spin.Drive (Calibrated Step)
open Tier (average Respects Slim)
open Feedback (summed)

variable {n : ℕ} {β : Group3 →* Equiv.Perm A} {f f' g g' : ∀ i, Word A i → ℝ} {T w : ℝ}

theorem Paid.step (h : Paid P κ y d D c C w T L e a m (2*(2*k+n)) I s N r.length)
    (hκ : 0 < κ) (hD : 0 ≤ D) (hc₀ : 0 < c) (hC : 0 ≤ C)
    (hw : 0 < w) (he : 0 < e) (he' : e ≤ d) (hew : e ≤ w)
    (hk : 1 ≤ k) (hn : 1 ≤ n) (hK : Respects β K)
    (t : Track A r J b G) (hr : r.kernel = Meet.Terminal.rule hc 0)
    (hp : Calibrated β κ I d D p f) (hp' : Calibrated β κ I d D p' f')
    (hq : Calibrated β κ I d D q g) (hq' : Calibrated β κ I d D q' g')
    (hs : K.push p = p') (ht : K.push q = q')
    (hscr : Screened μ r p (positive hp.lower hκ) d D)
    (hch : Charged μ r hp.homogeneous hp'.homogeneous (positive hp.lower hκ)
      (positive hp'.lower hκ) hs (2*I) d D f f')
    (hch' : Charged μ r hq.homogeneous hq'.homogeneous (positive hq.lower hκ)
      (positive hq'.lower hκ) ht (2*I) d D g g')
    (ho : Display (blockTable q (positive hq.lower hκ) m) J b (positive hq'.lower hκ) c C)
    (hcap : ∀ j ≤ N+1, ∀ x W S, |G (box j) (blockTable p (positive hp.lower hκ) m j) x W S| ≤
      L*(1+(N:ℝ))^3)
    (hV : Slim (positive hq'.lower hκ) (2*(2*k+n)) w T
      (summed q' (Relative.variation p' q' f' g') -
        advance hq.homogeneous (positive hq.lower hκ) ht
          (summed q (Relative.variation p q f g))))
    (hdis : distance (2*(2*(2*(2*k+n)))) a p q ≤ y) :
    Step β K q q' (Relative.variation p q (average β f) (average β g))
      (Relative.variation p' q' (average β f') (average β g')) k n
        (e/95/2) ((2*layerCost e)*y^((31:ℝ)/16)) (e/2) (y^(-(1:ℝ))) := by
  have h₁ := h.ready.projected hκ hD hc₀ hC hp.lower hq.lower hp.homogeneous hp'.homogeneous
    hq.homogeneous hq'.homogeneous t hr hs ht
    (fun j hj x W S => (hcap j (by omega) x W S).trans h.cap)
    hp.calibrated hq.calibrated hp'.calibrated.decays ho hscr hch he hdis
  have h₂ := h.ready.large
  have h₃ := h.ready.small
  have h₄ := h.ready.enough.restore (positive hp.lower hκ) (positive hp'.lower hκ)
    hch' hp.calibrated.decays hp'.calibrated.decays hq.calibrated.decays hq'.calibrated.decays
    (by omega) (by omega) hw he' h.raw h.shift hV h₁
  exact step_of_approx hκ hK hk hn (by have := h.ready.enough.le; omega)
    h.ready.enough.rate he hp hp' hq hq' ht h.ready.word.positive h.small h.total h.unit
    (hV.mono hew le_rfl) (h₄.mono le_rfl h.primitive h.accuracy)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
