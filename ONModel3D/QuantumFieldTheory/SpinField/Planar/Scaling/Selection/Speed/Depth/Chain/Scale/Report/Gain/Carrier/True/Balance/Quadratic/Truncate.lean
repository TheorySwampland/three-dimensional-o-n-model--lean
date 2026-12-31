module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Quadratic.Primitive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Quadratic.Lift
import Mathlib.Tactic.Abel

/-! Remove the full primitives under the original law. A moment of
the transferred residual suffices under the receiving law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset MeasureTheory Reference UniqueCFT.Report
open Meet.Reading (Hilbert)
open Meet.Taylor (table)
open Meet.Restart.Layer (translate)
open Recovery.Letter (Word)
open Tier (Slim lo)
open Feedback (summed)
open Real (exp)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p q : Letters A} {hp : ∀ S x, 0 < entries p S x} {hq : ∀ S x, 0 < entries q S x}
    {P : Precision} {i j k n s N I : ℕ} {c d D : ℝ}

variable {f : ∀ r, Word A r → ℝ} {B : ↥(box 1) → ∀ r, Word A r → ℝ}
    {X Y : Hilbert p} {hh : Homogeneous p} {b : ℝ}

theorem Sufficient.trim (h : Sufficient P k I s d D)
    (hp : ∀ S x, 0 < entries p S x) (hs : Within P s)
    (hf : Decays p (2*I) d D f) :
    NormLE p k (P.err 3)
      (summed p f - (Hilbert.tests p).expand (box s) (trimmed P f s)) :=
  trim_origin hp h.order h.rate h.size (hf.mono (h.extra.trans (by omega)) le_rfl le_rfl)
    hs.length h.error

theorem Sufficient.trimFlow (h : Sufficient P k I s d D)
    (hp : ∀ S x, 0 < entries p S x) (hh : Homogeneous p)
    (hn : Within P N) (hN : s+1 ≤ N) (hB : ∀ u, Decays p (2*I) d D (B u)) :
    NormLE p k (P.err 5)
      (flow hh (fun u => summed p (B u)) - (Hilbert.tests p).expand (box N) (flowWord P s N B)) := by
  have hk : 1 ≤ k := le_trans (by decide) h.order
  rw [expand_flowWord hh hN,flow_sub,flow]
  rw [← P.err_next 4]
  refine (NormLE.sum univ hk (D := P.err 4) ?_).mono ?_
  · intro u _
    have ht := h.trim hp (hn.lower (by omega)) (hB u)
    exact ((ht.shift hh u.val).sub ht hk).mono (P.err_plus 3 3)
  · rw [card_univ,Fintype.card_coe]
    exact mul_le_mul_of_nonneg_right (hn.lower (by omega : 1 ≤ N)).volume (P.err_nonneg _)

theorem trim_slim (hp : ∀ S x, 0 < entries p S x) (hk : 1 ≤ k)
    (hs : Within P s) (hb : 0 < b) (f : ∀ r, Word A r → ℝ) :
    Slim hp k b (2*exp (b*s)*P.H^3) ((Hilbert.tests p).expand (box s) (trimmed P f s)) :=
  (fixed_expand hp _).slim hk hb
    ((Moment.uniform (table p hp (box s)) k (P.pow_pos _).le (partial_bound P hs.length f)).expand hk)

/-- Replace full translation primitives by trimmed words before changing law.
The exact constant need not be bounded separately. -/
theorem Sufficient.moveFlow (h : Sufficient P k I s d D)
    (hh : Homogeneous p) (hh' : Homogeneous q) (hn : Within P N) (hN : s+1 ≤ N)
    (hb : 0 < b) (hB : ∀ u, Decays p (2*I) d D (B u))
    (ht : Parcel P (table p hp (box N)) (table q hq (box N)) k n)
    {F : Word A N → ℝ} (hf : ∀ x, |F x| ≤ P.H^10)
    (hx : NormLE p k (P.err 8)
      ((Hilbert.tests p).expand (box N) F - lo hp N
        (c • (Hilbert.tests p).one + flow hh (fun u => summed p (B u))))) :
    ApproxShifts hh' hq k b (2*exp (b*s)*P.H^3) (P.err (n+15))
      ((Hilbert.tests q).expand (box N) F) := by
  have hk : 1 ≤ k := le_trans (by decide) h.order
  have ho : lo hp N (Hilbert.tests p).one = (Hilbert.tests p).one := by
    rw [← Feedback.expand_one p (box N)]
    exact fixed_expand hp _ N le_rfl
  have he := (h.trimFlow hp hh hn hN hB).localize hp hk N
  rw [map_sub,fixed_expand hp _ N le_rfl] at he
  rw [map_add,map_smul,ho] at hx
  let G := F - flowWord P s N B
  have hg (x : Word A N) : |G x| ≤ P.H^11 :=
    P.abs_sub (hf x) (flowWord_bound (hn.lower (by omega)) hn hN B x)
  have hu : NormLE p k (P.err 11)
      ((Hilbert.tests p).expand (box N) G - c • (Hilbert.tests p).one) := by
    rw [show G = F - flowWord P s N B from rfl,← (Hilbert.tests p).expand_sub]
    convert ((hx.add he hk).mono ((P.err_plus 8 5).trans (P.err_mono (by decide : 9 ≤ 11)))) using 1
    abel
  have hr := ht.offset hk hg hu
  rw [show G = F - flowWord P s N B from rfl,← (Hilbert.tests q).expand_sub,
    expand_flowWord hh' hN,sub_right_comm,sub_sub] at hr
  exact ⟨c,fun u => (Hilbert.tests q).expand (box s) (trimmed P (B u) s),
    fun u => trim_slim hq hk (hn.lower (by omega)) hb (B u),hr.mono (P.err_mono (by omega))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
