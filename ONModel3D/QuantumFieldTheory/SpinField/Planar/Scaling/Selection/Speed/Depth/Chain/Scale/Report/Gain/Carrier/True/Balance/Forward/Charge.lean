module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Forward.Variation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Forward.Parcel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Turn.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Expansion.Forward
import Mathlib.Tactic.Positivity

/-! Convert a corrected finite word comparison into a full comparison of the original raw potentials. -/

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

omit [Nonempty A] in
theorem JetWindow.lower_parcel (h : JetWindow P κ y a t m N)
    (hκ : 0 < κ) (hl : Lower p κ) (hl' : Lower q κ)
    (hk : 0 < k) (hj : k ≤ j) (hdis : distance (2*((t+2)*j)) a p q ≤ y)
    (hn : n ≤ combine N m) :
    Parcel P (table p (Meet.Reading.positive hl hκ) (box n)) (table q (Meet.Reading.positive hl' hκ) (box n))
      k (5*(t+2)) := by
  have h₀ : 0 < j := by omega
  have hx := level_pos κ a n h.positive
  have hv := distance_close hκ hl hl' (by positivity) hdis n
  refine Parcel.mono (i := 0) ?_ (Nat.zero_le _)
  refine ⟨t+2,2*logLevel κ a n y,hv.right.lower hx (by positivity)
    ((Nat.mul_le_mul_left _ hj).trans (Nat.le_mul_of_pos_left _ (by decide))),?_⟩
  rw [P.err_zero,← mul_assoc]
  norm_num
  exact h.level _ hn

theorem Sufficient.smaller (h : Sufficient P j I s d D) (hk : 2 ≤ k) (hj : k ≤ j) :
    Sufficient P k I s d D :=
  ⟨hk,(Nat.mul_le_mul_left _ hj).trans h.extra,h.rate,h.size,h.tail⟩

set_option maxHeartbeats 600000 in
theorem Sufficient.raw_forward (h : Sufficient P j I s d D) (hw : JetWindow P κ y a t m N)
    (hκ : 0 < κ) (hk : 1 ≤ k) (hj : 2*(2*k) ≤ j) (hs : 16 ≤ s) (hn : s+1 ≤ N)
    (tr : Track A r J b G) (hr : r.kernel = Meet.Terminal.rule hc 0)
    (hp : Adjacent β K hκ μ r I d D p p' f f') (hq : Adjacent β K hκ μ r I d D q q' g g')
    (hcap : ∀ x S, |G (box N) (blockTable p (positive hp.base.lower hκ) m N) x (box N) S| ≤ P.H)
    (hdis : distance (2*((t+2)*j)) a p q ≤ y)
    (hc₀ : 0 < c) (hb : 0 < b₀) (hb' : b₀ ≤ d)
    (hT : T*(1-exp (-c))⁻¹*exp (-(c*N)) ≤ P.err 1)
    (hU : flowCost d (2*D)*(1-exp (-d))⁻¹*exp (-(d*N)) ≤ P.err 1)
    (hV : Slim (positive hq.top.lower hκ) (2*k) c T
      (summed q' (Relative.variation p' q' f' g') -
        advance hq.base.homogeneous (positive hq.base.lower hκ) hq.push
          (summed q (Relative.variation p q f g))))
    (hx : Turn P hq.top.homogeneous (positive hq.top.lower hκ) (2*k) N (24*(t+2)+51+r.length)
      ((Hilbert.tests q').expand (box N)
        (updateWord μ r (blockTable p (positive hp.base.lower hκ) m N) (placed (localBlock P m s f) N 0) -
         updateWord μ r (blockTable q (positive hq.base.lower hκ) m N) (placed (localBlock P m s f) N 0)) - Z)) :
    ApproxShifts hq.top.homogeneous (positive hq.top.lower hκ) (2*k) b₀
      (2*exp (b₀*s)*P.H^3 + pathCost b₀ N (P.H^(24*(t+2)+51+r.length)) + 2*D)
      (P.err (24*(t+2)+55+r.length))
      (summed q' (Relative.variation p' q' f' g') -
        advance hq.base.homogeneous (positive hq.base.lower hκ) hq.push
          (summed q (Relative.variation p q f g)) - Z) := by
  have hv := h.smaller (by omega : 2 ≤ 2*k) (by omega)
  have h₁ := positive hp.base.lower hκ
  have h₂ := positive hp.top.lower hκ
  have h₄ := positive hq.top.lower hκ
  have hi := hw.size.lower (le_combine N m)
  have hm := hw.size.lower (show m ≤ combine N m from Nat.le_add_left _ _)
  have hf := hp.base.calibrated.decays
  have hf' := hp.top.calibrated.decays
  have ho {v} (h₀ : v ≤ N) := hw.coarse hκ hp.base.lower hq.base.lower
    (by omega : 0 < 2*k) hj hdis tr hr h₂ h₄ hp.push hq.push h₀
  have ha := hv.moveCharge hr hp.charged hf hf' hq.top.homogeneous hm hi hn (by omega) hb
    (ho le_rfl) (tr.update_bound hm (hi.lower (by omega : s ≤ N)) hcap μ f)
  have ht := hv.receive_terms hr hq.base.homogeneous hq.top.homogeneous hq.push hf hf' hm
    (hi.lower (by omega)) (by omega)
    (fun _ hu => hw.lower_parcel hκ hp.base.lower hq.base.lower (by omega) (by omega)
      hdis ((hu.trans (by omega : s ≤ N)).trans (le_combine N m)))
    (fun _ hu => ho (by omega)) ha (hx.approximate hv.order hb)
  exact (hv.restore_terms h₁ h₂ hq.charged hf hf' hq.base.calibrated.decays
    hq.top.calibrated.decays (by omega) (by omega) hc₀ hb' hT hU hV ht).mono
    le_rfl le_rfl (P.err_mono (by omega))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
