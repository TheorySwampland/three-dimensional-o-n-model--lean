module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Quadratic.Recover
import Mathlib.Tactic.Abel

/-! Carry a prescribed finite correction through the change of law and the removal of the final projection. Only the uncorrected potential needs a tail bound. -/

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
    {f f' g g' : ∀ i, Word A i → ℝ} {b : ℝ}

theorem Sufficient.receive_terms (h : Sufficient P k I s d D)
    (hr : r.kernel = Meet.Terminal.rule hc 0)
    (hh : Homogeneous q) (hh' : Homogeneous q') (ht : K.push q = q')
    (hf : Decays p (2*I) d D f) (hf' : Decays p' (2*I) d D f')
    (hm : Within P m) (hs : Within P s) (hsN : s ≤ N)
    (hi : ∀ l ≤ s, Parcel P (table p hp (box l)) (table q hq (box l)) k n)
    (ho : ∀ l ≤ s, Parcel P (table p' hp' (box l)) (table q' hq' (box l)) k n)
    {M R : ℝ} {Z : Hilbert q'}
    (hx : ApproxShifts hh' hq' k b M (P.err (n+15))
      ((Hilbert.tests q').expand (box N) (sideWord P μ r (blockTable p hp m N) s f f')))
    (hy : ApproxShifts hh' hq' k b R (P.err j)
      ((Hilbert.tests q').expand (box N)
        (updateWord μ r (blockTable p hp m N) (placed (localBlock P m s f) N 0) -
         updateWord μ r (blockTable q hq m N) (placed (localBlock P m s f) N 0)) - Z)) :
    ApproxShifts hh' hq' k b (M+R) (P.err (max (n+15) j + 2))
      (lo hq' N (summed q' (sharpen p' q' f') -
        (advance hh hq ht (summed q (sharpen p q f)) +
          (Hilbert.tests q').expand (box N) (source μ r q q' hq hq' N))) - Z) := by
  have hk : 1 ≤ k := le_trans (by decide) h.order
  have he := panel_error hr hh hh' hq hq' ht hm hsN hk
    (h.sharp hp hq hs hf hi) (h.sharp hp' hq' hs hf' ho) μ
  have hu := hx.add hy hk
  rw [← add_sub_assoc,sideWord,← (Hilbert.tests q').expand_sub,← (Hilbert.tests q').expand_sub,
    sub_add_sub_cancel,(Hilbert.tests q').expand_sub] at hu
  refine ((hu.mono le_rfl le_rfl (P.err_plus (n+15) j)).perturb ?_ hk).mono le_rfl le_rfl
    ((P.err_plus (n+7) _).trans (P.err_mono (by omega)))
  rwa [sub_sub_sub_cancel_right]

omit [Nonempty A] in
theorem ApproxShifts.recover_terms {hh : Homogeneous p} {X Y Z : Hilbert p} {T R : ℝ}
    (hx : ApproxShifts hh hp k b R (P.err i) (lo hp N X - Z))
    (hy : ApproxShifts hh hp k d (2*D) (P.err 1) Y)
    (hxy : Slim hp k c T (X-Y)) (hk : 2 ≤ k) (hc : 0 < c) (hd : 0 < d)
    (ht : T*(1-exp (-c))⁻¹*exp (-(c*N)) ≤ P.err 1)
    (hu : flowCost d (2*D)*(1-exp (-d))⁻¹*exp (-(d*N)) ≤ P.err 1) :
    ApproxShifts hh hp k b R (P.err (max 3 i + 1)) (X-Z) := by
  obtain ⟨a,B,hB,h⟩ := hy
  have hk' : 1 ≤ k := by omega
  have hf := flow_slim hh hk hd hB
  have h₁ : NormLE p k (P.err 1) (X-Y-lo hp N (X-Y)) := NormLE.mono (hxy.tail hk hc N) ht
  have h₂ : NormLE p k (P.err 1) (flow hh B-lo hp N (flow hh B)) := NormLE.mono (hf.tail hk hd N) hu
  have ho : lo hp N (Hilbert.tests p).one = (Hilbert.tests p).one := by
    rw [← Feedback.expand_one p (box N)]
    exact fixed_expand hp _ N le_rfl
  have he := ((h₁.add h₂ hk').mono (P.err_plus 1 1)).add
    ((h.sub (h.localize hp hk' N) hk').mono (P.err_plus 1 1)) hk'
  refine (hx.perturb (δ := P.err 3) ?_ hk').mono le_rfl le_rfl (P.err_plus 3 i)
  have ht₀ : NormLE p k (P.err 3) _ := he.mono (P.err_plus 2 2)
  convert ht₀ using 1
  simp only [map_sub,map_add,map_smul,ho]
  abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
