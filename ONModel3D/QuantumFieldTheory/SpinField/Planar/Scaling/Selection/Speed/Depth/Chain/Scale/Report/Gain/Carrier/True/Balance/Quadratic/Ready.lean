module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Quadratic.Recover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Quadratic.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Quadratic.Response

/-! Recover the projected comparison of the transferred potential
using the two finite word expansions and one common reading schedule. -/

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
    {p q p' q' : Letters A} {hp : ∀ S x, 0 < entries p S x} {hq : ∀ S x, 0 < entries q S x}
    {hp' : ∀ S x, 0 < entries p' S x} {hq' : ∀ S x, 0 < entries q' S x}
    {κ y d D c C L e : ℝ}

/-- Price and scale conditions shared by the two chains. -/
structure Ready (P : Precision) (κ y d D c C : ℝ) (a m k I s N len : ℕ) : Prop where
  enough : Sufficient P k I s d D
  word : WindowBound P κ y a m N
  large : 32 ≤ s
  small : 72*s ≤ N
  limit : N ≤ 128*s
  length : (len:ℝ) ≤ P.H
  cost : 1+C ≤ P.H
  screen : exp (-(d/k*s)) ≤ P.E
  display : exp (-(c/k*s)) ≤ P.E

variable {f f' g g' : ∀ i, Word A i → ℝ}

theorem Ready.transfer (h : Ready P κ y d D c C a m k I s N r.length)
    (hκ : 0 < κ) (hD : 0 ≤ D) (hc₀ : 0 < c) (hC : 0 ≤ C)
    (hl : Lower p κ) (hl' : Lower q κ) (hh : Homogeneous p) (hhq : Homogeneous q)
    (hh' : Homogeneous q') (t : Track A r J b G)
    (hcap : ∀ j ≤ N, ∀ x W S, |G (box j) (blockTable p hp m j) x W S| ≤ P.H)
    (hf : Relative.Calibrated p I d D f) (hg : Relative.Calibrated q I d D g)
    (hobs : Display (blockTable q hq m) J b hq' c C)
    (hscr : Screened μ r p hp d D) (he : 0 < e)
    (hdis : distance (2*(2*k)) a p q ≤ y) :
    ApproxShifts hh' hq' k e (pathCost e N (P.H^33)) (P.err 85)
      ((Hilbert.tests q').expand (box N)
        (updateWord μ r (blockTable p hp m N) (placed (localBlock P m s f) N 0) -
          updateWord μ r (blockTable q hq m N) (placed (localBlock P m s f) N 0))) := by
  have hk : 0 < k := lt_of_lt_of_le (by decide) h.enough.order
  have hn := h.small
  have hs := h.large
  have hw := h.word.size.lower (show N ≤ combine N m by have := child_room m N; omega)
  have hL := h.word.floor _ le_rfl
  have ha := h.word.level _ le_rfl
  have hu := (block_close hκ hl hl' (by omega : 0 < 2*k) hdis m N).lower
    (level_pos _ _ _ h.word.positive) hk (by omega)
  have hr := room m (by omega : 16 ≤ s) (by omega : 64*s ≤ N)
  have hu₁ := log_bulk h.enough hr h.word.size hL hκ hp hh hl hf
  have hu₂ := log_bulk h.enough hr h.word.size hL hκ hq hhq hl' hg
  obtain ⟨h₁,h₂⟩ := log_bulk_transfer hu₁ hu₂ hk (hw.lower (by omega)) (hu.parcel ha)
  have hpair := hobs.pairing hc₀ hC h.cost h.enough.order hs hn hw h.display
  have h₀ : Coherent (blockTable p hp m) := fun {_ _ _} hw' => block_crop hp hh hw' m
  have hb := ScreenBudget.of_close (q := blockTable q hq m) t h₀ hk
    (by omega : 16 ≤ s) (by omega : 8*s+s ≤ N) h.limit hw h.length hcap
    h.enough.rate hD h.enough.size h.screen (hscr N) hu ha
  exact hb.exchange hh' hpair h.length hu hL ha he h₁ h₂

theorem Ready.projected (h : Ready P κ y d D c C a m k I s N r.length)
    (hκ : 0 < κ) (hD : 0 ≤ D) (hc₀ : 0 < c) (hC : 0 ≤ C)
    (hl : Lower p κ) (hl' : Lower q κ) (hh : Homogeneous p) (hhp : Homogeneous p')
    (hhq : Homogeneous q) (hh' : Homogeneous q') (t : Track A r J b G)
    (hr : r.kernel = Meet.Terminal.rule hc 0) (hs : K.push p = p') (ht : K.push q = q')
    (hcap : ∀ j ≤ N, ∀ x W S, |G (box j) (blockTable p hp m j) x W S| ≤ P.H)
    (hf : Relative.Calibrated p I d D f) (hg : Relative.Calibrated q I d D g)
    (hf' : Decays p' (2*I) d D f') (hobs : Display (blockTable q hq m) J b hq' c C)
    (hscr : Screened μ r p hp d D)
    (hch : Charged μ r hh hhp hp hp' hs (2*I) d D f f') (he : 0 < e)
    (hdis : distance (2*(2*k)) a p q ≤ y) :
    ApproxShifts hh' hq' k e (2*exp (e*s)*P.H^3 + pathCost e N (P.H^33)) (P.err 87)
      (Tier.lo hq' N (Feedback.summed q' (sharpen p' q' f') -
        (advance hhq hq ht (Feedback.summed q (sharpen p q f)) +
          (Hilbert.tests q').expand (box N) (source μ r q q' hq hq' N)))) := by
  have hk : 0 < k := lt_of_lt_of_le (by decide) h.enough.order
  have hn := h.small
  have hs₀ := h.large
  have hN : N ≤ combine N m := by have := child_room m N; omega
  have hw := h.word.size.lower hN
  have hm := h.word.size.lower (show m ≤ combine N m from Nat.le_add_left _ _)
  have hi {l} (h₀ : l ≤ combine N m) := h.word.fine hκ hl hl' hk hdis h₀
  have ho {l} (h₀ : l ≤ N) := h.word.coarse hκ hl hl' hk hdis t hr hp' hq' hs ht h₀
  have hx := h.enough.moveCharge hr hch hf.decays hf' hh' hm hw (by omega)
    (by omega) he (ho le_rfl) (t.update_bound hm (hw.lower (by omega : s ≤ N))
      (fun x S => hcap N le_rfl x _ S) μ f)
  have hy := h.transfer hκ hD hc₀ hC hl hl' hh hhq hh' t hcap hf hg hobs hscr he hdis
  exact h.enough.received hr hhq hh' ht hf.decays hf' hm (hw.lower (by omega))
    (by omega) (fun l _ => hi (by omega : l ≤ combine N m)) (fun l _ => ho (by omega : l ≤ N)) hx hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
