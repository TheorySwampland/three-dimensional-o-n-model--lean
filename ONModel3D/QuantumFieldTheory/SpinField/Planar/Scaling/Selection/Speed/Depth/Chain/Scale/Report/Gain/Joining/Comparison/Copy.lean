module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Transport.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Link
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Quadratic.Admissible
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact.Limit.Canon
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Series
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A bounded column on a finite box approximates a moving vector.
Only that box, and not the full infinite law, is compared in total variation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Comparison

open Finset Filter MeasureTheory Reference Carrier Carrier.Balance
open Meet.Reading (Hilbert project)
open Meet.Taylor (table)
open Tier (Slim lo)
open Recovery.Letter (Word)
open Joining.Transport (reading reading_bound expand_reading Near)
open Carrier.Contact (Words Follows)
open Real (exp)
open Critical.Cut (box_subset)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p q : Letters A} {hp : Trace.Strict p} {hq : Trace.Strict q}
    {V : Hilbert p} {W : Hilbert q} {k n N r i : ℕ} {c C d D e E b B ε δ : ℝ}

section

structure Copy (hp : Trace.Strict p) (hq : Trace.Strict q) (k N : ℕ) (ε : ℝ)
    (V : Hilbert p) (W : Hilbert q) where
  f : Word A N → ℝ
  bound : ℝ
  tolerance : ℝ
  positive : 0 ≤ bound
  nonneg : 0 ≤ tolerance
  price : bound*tolerance ≤ ε
  bounded : ∀ y, |f y| ≤ bound
  close : Near (table p hp (box N)) (table q hq (box N)) (tolerance^k)
  actual : NormLE p k ε (V - (Hilbert.tests p).expand (box N) f)
  target : W = (Hilbert.tests q).expand (box N) f

theorem Copy.eps (h : Copy hp hq k N ε V W) : 0 ≤ ε :=
  (mul_nonneg h.positive h.nonneg).trans h.price

theorem Copy.whole (h : Copy hp hq k N ε V W) (hk : 0 < k) (hw : NormLE q k D W) :
    NormLE p k (D+2*ε) V := by
  rw [h.target] at hw
  have ht := Near.moment (Near.symm h.close) hk h.nonneg h.positive h.bounded (NormLE.word hw hk hq)
  have he := h.actual.add (ht.expand hk) hk
  rw [sub_add_cancel] at he
  exact he.mono (by linarith only [h.price])

theorem Copy.local_read (h : Copy hp hq k N ε V W) (hk : 0 < k) (hr : r ≤ N)
    (hw : NormLE q k D (W-lo hq r W)) :
    NormLE p k (D+3*ε) (V-(Hilbert.tests p).expand (box r) (reading hq r W)) := by
  let g := reading hq r W
  have hg (y : Word A r) : |g y| ≤ h.bound := by
    exact (congrArg (fun T => |reading hq r T y|) h.target).trans_le
      (reading_bound hq h.bounded _ _)
  let f := fun y => h.f y - g (project (box_subset hr) y)
  have hf (y : Word A N) : |f y| ≤ 2*h.bound :=
    (abs_sub ..).trans ((add_le_add (h.bounded _) (hg _)).trans_eq (two_mul _).symm)
  have hm : Moment (table q hq (box N)) k D f := by
    apply NormLE.word _ hk hq
    change NormLE q k D ((Hilbert.tests q).expand (box N) (h.f - g ∘ project (box_subset hr)))
    rw [← (Hilbert.tests q).expand_sub,← (Hilbert.tests q).expand_refine,← h.target]
    unfold g
    rwa [expand_reading hq r W]
  have hh := (Near.moment (Near.symm h.close) hk h.nonneg (mul_nonneg zero_le_two h.positive) hf hm).expand hk
  change NormLE p k _ ((Hilbert.tests p).expand (box N) (h.f - g ∘ project (box_subset hr))) at hh
  rw [← (Hilbert.tests p).expand_sub,← (Hilbert.tests p).expand_refine] at hh
  exact (h.actual.chain hh hk).mono (by linarith only [h.price])

end

/-! For radii larger than the transport box use the entire finite
column. Smaller radii use its conditional mean under the target law. -/

section

theorem Copy.approximate (h : Copy hp hq k N ε V W) (hk : 2 ≤ k)
    (hd : 0 < d) (hw : Slim hq k d D W) (r : ℕ) :
    ∃ Y, FixedOn hp r Y ∧ NormLE p k (seriesCost d D*exp (-(d*r))+3*ε) (V-Y) := by
  rcases le_total r N with hr|hr
  · exact ⟨_,fixed_expand hp _,h.local_read (by omega) hr (hw.tail hk hd r)⟩
  refine ⟨_,fun n hn => fixed_expand hp h.f n (hr.trans hn),h.actual.mono ?_⟩
  have ht := mul_nonneg (seriesCost_nonneg hd hw.nonneg) (Real.exp_pos (-(d*r))).le
  linarith only [ht,h.eps]

theorem Copy.increments (h : Copy hp hq k N ε V W) (hk : 2 ≤ k)
    (hd : 0 < d) (hw : Slim hq k d D W) (r : ℕ) :
    lpNorm (lo hp (r+1) V - lo hp r V : Hilbert p) k p.toMeasure ≤
      2*seriesCost d D*exp (-(d*r))+6*ε := by
  obtain ⟨Y,hy,hv⟩ := h.approximate hk hd hw r
  have ht := (Tier.step_lp (hp := hp) (by omega) hv r (r+1)).2
  rw [map_sub,map_sub,hy r le_rfl,hy (r+1) (by omega),sub_sub_sub_cancel_right] at ht
  linarith only [ht]

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Comparison
end
