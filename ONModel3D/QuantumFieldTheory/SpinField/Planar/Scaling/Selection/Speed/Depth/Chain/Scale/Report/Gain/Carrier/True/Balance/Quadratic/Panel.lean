module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Quadratic.Update
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Quadratic.Truncate
import Mathlib.Tactic.Abel

/-! Project the charged identity onto the common box. After a change
of law the same finite update represents the left potential modulo shifts. -/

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

def sideWord (P : Precision) (μ : Schedule) (r : Route A (Word A m))
    (u : Law (Word (Word A m) N)) (s : ℕ) (f f' : ∀ i, Word A i → ℝ) :=
  placed (trimmed P f' s) N 0 - updateWord μ r u (placed (localBlock P m s f) N 0)

theorem panel_error (hr : r.kernel = Meet.Terminal.rule hc 0)
    (hh : Homogeneous p) (hh' : Homogeneous p') (hp : ∀ S x, 0 < entries p S x)
    (hp' : ∀ S x, 0 < entries p' S x) (ht : K.push p = p')
    (hm : Within P m) (hs : s ≤ N) (hk : 1 ≤ k)
    {X : Hilbert p} {Y : Hilbert p'}
    (hx : NormLE p k (P.err i)
      (X - (Hilbert.tests p).expand (box s) (trimmed P f s)))
    (hy : NormLE p' k (P.err i)
      (Y - (Hilbert.tests p').expand (box s) (trimmed P f' s))) (μ : Schedule) :
    NormLE p' k (P.err (i+2))
      (lo hp' N (Y - (advance hh hp ht X +
        (Hilbert.tests p').expand (box N) (source μ r p p' hp hp' N))) -
        (Hilbert.tests p').expand (box N) (sideWord P μ r (blockTable p hp m N) s f f')) := by
  have h₁ := hy.localize hp' hk N
  have h₂ := hx.predict hh hp hp' ht hk hm.volume N
  rw [map_sub,fixed_expand hp' _ N hs] at h₁
  rw [map_sub,map_sub] at h₂
  rw [sideWord,← (Hilbert.tests p').expand_sub,expand_center hh' _ hs,
    expand_updateWord hr hh hp hp' ht P f hs,map_sub,map_add,fixed_expand hp' _ N le_rfl]
  convert ((h₁.sub h₂ hk).mono ((P.err_plus i (i+1)).trans
    (P.err_mono (by omega : max i (i+1)+1 ≤ i+2)))) using 1
  abel

theorem Sufficient.price (h : Sufficient P k I s d D) (hs : s ≤ N) :
    D*exp (-(d*N)) ≤ P.err 1 := by
  rw [Precision.err,pow_one]
  exact mul_le_mul h.size ((h.later hs).trans
    (pow_le_of_le_one P.positive.le P.small h.index.ne')) (Real.exp_pos _).le P.pos.le

theorem Sufficient.moveCharge (h : Sufficient P k I s d D)
    (hr : r.kernel = Meet.Terminal.rule hc 0)
    {hh : Homogeneous p} {hh' : Homogeneous p'} {ht : K.push p = p'}
    (hcharge : Charged μ r hh hh' hp hp' ht (2*I) d D f f')
    (hf : Decays p (2*I) d D f) (hf' : Decays p' (2*I) d D f')
    (hq₀ : Homogeneous q') (hm : Within P m) (hn : Within P N) (hN : s+1 ≤ N)
    (hl : 16 ≤ N) (hb : 0 < b)
    (hpq : Parcel P (table p' hp' (box N)) (table q' hq' (box N)) k n)
    (hu : ∀ y, |updateWord μ r (blockTable p hp m N)
      (placed (localBlock P m s f) N 0) y| ≤ P.H^5) :
    ApproxShifts hq₀ hq' k b (2*exp (b*s)*P.H^3) (P.err (n+15))
      ((Hilbert.tests q').expand (box N) (sideWord P μ r (blockTable p hp m N) s f f')) := by
  have hk : 1 ≤ k := le_trans (by decide) h.order
  have hs : s ≤ N := by omega
  have hx := panel_error hr hh hh' hp hp' ht hm hs hk (h.trim hp (hn.lower hs) hf)
    (h.trim hp' (hn.lower hs) hf') μ
  obtain ⟨U,_,⟨a,B,hB,hS⟩,hu'⟩ := hcharge
  obtain ⟨z,hz⟩ := hu' N hl
  rw [expand_offset] at hz
  have hy : NormLE p' k (P.err 1)
      (U - ((Hilbert.tests p').expand (box N) (source μ r p p' hp hp' N) +
        z • (Hilbert.tests p').one)) :=
    NormLE.mono (lp_exponent (show k ≤ 2*I by have := h.le; omega) hz) (h.price hs)
  refine h.moveFlow hh' hq₀ hn hN hb hB hpq (c := a+z) ?_ ?_
  · intro x
    exact (P.abs_sub (placed_bound (P.pow_pos 3).le
      (partial_bound P (hn.lower hs).length f') N 0 x) (hu x)).trans (P.pow_mono (by decide))
  rw [add_smul,flow,add_right_comm (a • _),← hS]
  convert ((hx.reverse.add (hy.localize hp' hk N) hk).mono
    ((P.err_plus 5 1).trans (P.err_mono (by decide : 6 ≤ 8)))) using 1
  simp only [map_sub,map_add]
  abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
