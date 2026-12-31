module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Quadratic.Restore
import Mathlib.Tactic.Abel

/-! Recover the unprojected, unaveraged variation at the precision
needed for the centered symmetric comparison. -/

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

theorem Charged.lower {hh : Homogeneous p} {hh' : Homogeneous p'} {ht : K.push p = p'}
    (h : Charged μ r hh hh' hp hp' ht I d D f f') (hk : k ≤ I) :
    Charged μ r hh hh' hp hp' ht k d D f f' := by
  obtain ⟨U,hU,hS,h⟩ := h
  refine ⟨U,hU.mono hk le_rfl le_rfl,hS.mono hk le_rfl le_rfl,fun N hN => ?_⟩
  obtain ⟨z,hz⟩ := h N hN
  exact ⟨z,lp_exponent hk hz⟩

omit [Nonempty A] in
theorem ApproxShifts.recover {hh : Homogeneous p} {X Y : Hilbert p} {T R : ℝ}
    (hx : ApproxShifts hh hp k b R (P.err i) (lo hp N X))
    (hy : ApproxShifts hh hp k d (2*D) (P.err 1) Y)
    (hxy : Slim hp k c T (X-Y)) (hk : 2 ≤ k) (hc : 0 < c) (hd : 0 < d)
    (ht : T*(1-exp (-c))⁻¹*exp (-(c*N)) ≤ P.err 1)
    (hu : flowCost d (2*D)*(1-exp (-d))⁻¹*exp (-(d*N)) ≤ P.err 1) :
    ApproxShifts hh hp k b R (P.err (max 3 i + 1)) X := by
  refine (hx.unproject hy hxy hk hc hd).mono le_rfl le_rfl ?_
  have he := (add_le_add ht hu).trans (P.err_plus 1 1)
  have hf := (add_le_add he (P.err_plus 1 1)).trans (P.err_plus 2 2)
  exact (add_le_add hf le_rfl).trans (P.err_plus 3 i)

variable {g g' : ∀ i, Word A i → ℝ}

theorem Sufficient.restore (h : Sufficient P (2*k) I s d D)
    {hh : Homogeneous q} {hh' : Homogeneous q'} {ht : K.push q = q'}
    (hp : ∀ V x, 0 < entries p V x) (hp' : ∀ V x, 0 < entries p' V x)
    (hg₀ : Charged μ r hh hh' hq hq' ht (2*I) d D g g')
    (hf : Decays p (2*I) d D f) (hf' : Decays p' (2*I) d D f')
    (hg : Decays q (2*I) d D g) (hg' : Decays q' (2*I) d D g')
    {R T : ℝ} (hN : 16 ≤ N) (hs : s ≤ N) (hc : 0 < c) (hb : b ≤ d)
    (hT : T*(1-exp (-c))⁻¹*exp (-(c*N)) ≤ P.err 1)
    (hU : flowCost d (2*D)*(1-exp (-d))⁻¹*exp (-(d*N)) ≤ P.err 1)
    (hV : Slim hq' (2*k) c T
      (summed q' (Relative.variation p' q' f' g') -
        advance hh hq ht (summed q (Relative.variation p q f g))))
    (hx : ApproxShifts hh' hq' (2*k) b R (P.err i)
      (lo hq' N (summed q' (sharpen p' q' f') -
        (advance hh hq ht (summed q (sharpen p q f)) +
          (Hilbert.tests q').expand (box N) (source μ r q q' hq hq' N))))) :
    ApproxShifts hh' hq' (2*k) b (R+2*D) (P.err (max 3 i + 2))
      (summed q' (Relative.variation p' q' f' g') -
        advance hh hq ht (summed q (Relative.variation p q f g))) := by
  have hk : 1 ≤ k := by have := h.order; omega
  have hi : 2*k ≤ 2*I := h.le.trans (by omega)
  have h₀ := hg₀.lower hi
  have h₁ := hf.mono hi le_rfl le_rfl
  have h₂ := hf'.mono hi le_rfl le_rfl
  have h₃ := hg.mono hi le_rfl le_rfl
  have h₄ := hg'.mono hi le_rfl le_rfl
  have hy := (h₀.approx h.order h.rate hN).mono le_rfl le_rfl (h.price hs)
  have hu := hx.recover hy (T := T) (c := c)
  rw [sum_variation hp hq hk h.rate h₁ h₃,sum_variation hp' hq' hk h.rate h₂ h₄,map_sub] at hV
  have he := hu (by convert hV using 1; abel) h.order hc h.rate hT hU
  refine (split_raw hp hp' h₀ hk h.rate hb hN h₁ h₂ h₃ h₄ he).mono le_rfl le_rfl ?_
  exact ((add_le_add le_rfl (h.price hs)).trans (P.err_plus _ 1)).trans (P.err_mono (by omega))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
