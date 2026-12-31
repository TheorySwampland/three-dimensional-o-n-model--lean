module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Quadratic.Panel
import Mathlib.Tactic.Abel

/-! Combine the transferred shift primitives and the finite posterior
comparison before removing the projection in the receiving law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset MeasureTheory Reference UniqueCFT.Report
open Meet.Reading (Hilbert)
open Meet.Taylor (table)
open Meet.Restart.Layer (translate)
open Recovery.Letter (Word)
open Tier (Route Slim lo)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Feedback (summed)
open Real (exp)
open scoped Classical

variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p q : Letters A} {hp : ∀ S x, 0 < entries p S x} {hq : ∀ S x, 0 < entries q S x}
    {P : Precision} {i j k n s N I : ℕ} {c d D : ℝ}
    {m : ℕ} {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {r : Route A (Word A m)} {μ : Schedule} {p' q' : Letters A}
    {hp' : ∀ S x, 0 < entries p' S x} {hq' : ∀ S x, 0 < entries q' S x}
    {f f' : ∀ i, Word A i → ℝ} {b : ℝ}

omit [Nonempty A] in
theorem Sufficient.sharp (h : Sufficient P k I s d D)
    (hp : ∀ V x, 0 < entries p V x) (hq : ∀ V x, 0 < entries q V x)
    (hs : Within P s) (hf : Decays p (2*I) d D f)
    (hc : ∀ l ≤ s, Parcel P (table p hp (box l)) (table q hq (box l)) k n) :
    NormLE q k (P.err (n+5))
      (summed q (sharpen p q f) - (Hilbert.tests q).expand (box s) (trimmed P f s)) :=
  trim_sharp hp hq h.order h.rate h.size (hf.mono (h.extra.trans (by omega)) le_rfl le_rfl)
    hs.length h.error hc

omit [Nonempty A] in
theorem ApproxShifts.add {hh : Homogeneous p} {X Y : Hilbert p} {E ε η : ℝ}
    (hx : ApproxShifts hh hp k d D ε X) (hy : ApproxShifts hh hp k d E η Y)
    (hk : 1 ≤ k) : ApproxShifts hh hp k d (D+E) (ε+η) (X+Y) := by
  obtain ⟨a,B,hB,hx⟩ := hx
  obtain ⟨a',B',hB',hy⟩ := hy
  refine ⟨a+a',fun u => B u + B' u,fun u => (hB u).add hk (hB' u),?_⟩
  have he : flow hh (fun u => B u + B' u) = flow hh B + flow hh B' := by
    rw [flow,flow,flow,← sum_add_distrib]
    exact sum_congr rfl fun u _ => by rw [map_add,add_sub_add_comm]
  rw [he,add_smul,← add_add_add_comm (a • _) (flow hh B),add_sub_add_comm]
  exact hx.add hy hk

theorem Sufficient.received (h : Sufficient P k I s d D)
    (hr : r.kernel = Meet.Terminal.rule hc 0)
    (hh : Homogeneous q) (hh' : Homogeneous q') (ht : K.push q = q')
    (hf : Decays p (2*I) d D f) (hf' : Decays p' (2*I) d D f')
    (hm : Within P m) (hs : Within P s) (hsN : s ≤ N)
    (hi : ∀ l ≤ s, Parcel P (table p hp (box l)) (table q hq (box l)) k n)
    (ho : ∀ l ≤ s, Parcel P (table p' hp' (box l)) (table q' hq' (box l)) k n)
    {M R : ℝ}
    (hx : ApproxShifts hh' hq' k b M (P.err (n+15))
      ((Hilbert.tests q').expand (box N) (sideWord P μ r (blockTable p hp m N) s f f')))
    (hy : ApproxShifts hh' hq' k b R (P.err j)
      ((Hilbert.tests q').expand (box N)
        (updateWord μ r (blockTable p hp m N) (placed (localBlock P m s f) N 0) -
         updateWord μ r (blockTable q hq m N) (placed (localBlock P m s f) N 0)))) :
    ApproxShifts hh' hq' k b (M+R) (P.err (max (n+15) j + 2))
      (lo hq' N (summed q' (sharpen p' q' f') -
        (advance hh hq ht (summed q (sharpen p q f)) +
          (Hilbert.tests q').expand (box N) (source μ r q q' hq hq' N)))) := by
  have hk : 1 ≤ k := le_trans (by decide) h.order
  have he := panel_error hr hh hh' hq hq' ht hm hsN hk
    (h.sharp hp hq hs hf hi) (h.sharp hp' hq' hs hf' ho) μ
  have hu := hx.add hy hk
  rw [sideWord,← (Hilbert.tests q').expand_sub,← (Hilbert.tests q').expand_sub,
    sub_add_sub_cancel,(Hilbert.tests q').expand_sub] at hu
  refine ((hu.mono le_rfl le_rfl (P.err_plus (n+15) j)).perturb he hk).mono le_rfl le_rfl ?_
  exact (P.err_plus _ _).trans (P.err_mono (by omega))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
