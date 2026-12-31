module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Forward.Restore
import Mathlib.Tactic.Abel

/-! Subtract the charge on the receiving law and leave the prescribed finite correction unchanged. -/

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

theorem Sufficient.restore_terms (h : Sufficient P (2*k) I s d D)
    {hh : Homogeneous q} {hh' : Homogeneous q'} {ht : K.push q = q'}
    (hp : ∀ V x, 0 < entries p V x) (hp' : ∀ V x, 0 < entries p' V x)
    (hg₀ : Charged μ r hh hh' hq hq' ht (2*I) d D g g')
    (hf : Decays p (2*I) d D f) (hf' : Decays p' (2*I) d D f')
    (hg : Decays q (2*I) d D g) (hg' : Decays q' (2*I) d D g')
    {R T : ℝ} {Z : Hilbert q'} (hN : 16 ≤ N) (hs : s ≤ N) (hc : 0 < c) (hb : b ≤ d)
    (hT : T*(1-exp (-c))⁻¹*exp (-(c*N)) ≤ P.err 1)
    (hU : flowCost d (2*D)*(1-exp (-d))⁻¹*exp (-(d*N)) ≤ P.err 1)
    (hV : Slim hq' (2*k) c T
      (summed q' (Relative.variation p' q' f' g') -
        advance hh hq ht (summed q (Relative.variation p q f g))))
    (hx : ApproxShifts hh' hq' (2*k) b R (P.err i)
      (lo hq' N (summed q' (sharpen p' q' f') -
        (advance hh hq ht (summed q (sharpen p q f)) +
          (Hilbert.tests q').expand (box N) (source μ r q q' hq hq' N))) - Z)) :
    ApproxShifts hh' hq' (2*k) b (R+2*D) (P.err (max 3 i + 2))
      (summed q' (Relative.variation p' q' f' g') -
        advance hh hq ht (summed q (Relative.variation p q f g)) - Z) := by
  have hk : 1 ≤ k := by have := h.order; omega
  have hi : 2*k ≤ 2*I := h.le.trans (by omega)
  have h₀ := hg₀.lower hi
  have h₁ := hf.mono hi le_rfl le_rfl
  have h₂ := hf'.mono hi le_rfl le_rfl
  have h₃ := hg.mono hi le_rfl le_rfl
  have h₄ := hg'.mono hi le_rfl le_rfl
  have hy := (h₀.approx h.order h.rate hN).mono le_rfl le_rfl (h.price hs)
  have hu := hx.recover_terms hy (T := T) (c := c)
  rw [sum_variation hp hq hk h.rate h₁ h₃,sum_variation hp' hq' hk h.rate h₂ h₄,map_sub] at hV ⊢
  have he := hu (by convert hV using 1; abel) h.order hc h.rate hT hU
  have hv := he.sub (hy.mono hb le_rfl le_rfl) (by omega)
  convert hv.mono le_rfl le_rfl ((P.err_plus _ _).trans (P.err_mono (by omega :
    max (max 3 i+1) 1 + 1 ≤ max 3 i+2))) using 1
  abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
