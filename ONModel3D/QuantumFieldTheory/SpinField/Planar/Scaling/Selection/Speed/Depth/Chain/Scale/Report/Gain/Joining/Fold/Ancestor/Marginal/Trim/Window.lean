module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Trim.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Node.Range
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Node.Charge
import Mathlib.Tactic.Positivity

/-! On the inner half the predicted local contribution is exactly the original finite potential. At the edge it uses only the shifted small output box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Trim

open Finset Reference UniqueCFT.Report
open Recovery.Layer.Band.Tree (combine extract group le_combine child)
open Recovery.Letter (Word)
open Critical.Cut (box_subset)
open Chain.Scale.Report.Gain (ReadsOn)
open Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Carrier.Balance
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open StatisticalMechanics (mem_move)
open Actual.Update
open Actual.Update.Ring
open Meet.Taylor (table)
open Real (exp)
open scoped Classical

local notation "τ" => StatisticalMechanics.move

variable {A U I : Type} {m N n s r d k : ℕ} {u v : Site}
    {P : Precision} {H : Layers A} {δ D : ℝ}

open Slide (image turn Fits port)
open Node (sprout active)
open Meet.Taylor (kernel)
open PowerSeries (coeff)

variable [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {q z : Letters A} {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {T : Tier.Route A (Word A m)} {J : Word A m → Law U} {b : U → A}
    {G : Book (Word A m) U}
    (t : Track A T J b G) (ht : T.kernel = Meet.Terminal.rule hc 0)
    (hq : ∀ S x, 0 < entries q S x) (hz : ∀ S x, 0 < entries z S x)

def window (hc : Meet.Mixing.Interior K)
    (hq : ∀ S x, 0 < entries q S x) (H : Layers A) (d N s : ℕ) (u : Site) (y : Word A s) :=
  ((d:ℝ)+1)⁻¹ * coeff d (Meet.Taylor.response ((table q hq (box (combine s m))).posterior
    (kernel (Meet.Terminal.support hc s)) y)
    (limited (port m N s u) H (combine s m)) (stem (active m N u) H s))

omit [Nonempty A] in
theorem window_inner (hc : Meet.Mixing.Interior K) (H : Layers A) (d : ℕ)
    (hu : u ∈ box (N/2)) (hs : 8*s ≤ N) (hN : 4 ≤ N) :
    window hc hq H d N s u = potential hc hq s d H := by
  have hp : port m N s u = full m s := by
    refine filter_true_of_mem fun v hv => (Node.inner_move m hu hs hN)
      ((mem_move _ v).mpr (box_subset (by omega : 3*combine s m/4 ≤ combine s m) hv))
  funext y
  rw [window,hp,Node.active_all m hu hN,limited_full,stem_full,potential_coeff]

include t ht in
theorem window_read (H : Layers A) (d N : ℕ) (u : Site)
    (x : Word (Word A m × U) s) :
    window hc hq H d N s u (lastWord b x) =
      ((d:ℝ)+1)⁻¹ * Fibre.response (record hq J s) (lastWord b) d
        (limited (port m N s u) H (combine s m) ∘ Fibre.fine)
        (stem (active m N u) H s ∘ Fibre.fine) x := by
  unfold record
  rw [Fibre.transport (Fibre.read t ht hq x)]
  rfl

include t ht in
theorem localized {e : Equiv.Perm ↥(box N)} (he : Fits u s e)
    (hh : Homogeneous q) (hp : K.push q = z)
    (hk : 0 < k) (hd : 0 < δ) (hD : D ≤ P.H)
    (hf : Decays q ((P.reserve+1)*Fibre.order d k) δ D H)
    (hδ : exp (-(δ*r)) ≤ P.E)
    (h : τ u (box s) ⊆ box N) (hs : s ≤ N) (hr : 16 ≤ r) (h₀ : cover d r ≤ s)
    (hN : Within P (combine N m)) (ha : Fibre.Budget P d)
    (h₁ : Shields P (b ∘ Prod.snd) (image (record hq J N) e) d k r)
    (h₂ : Shields P (b ∘ Prod.snd) (record hq J s) d k r) :
    Moment (table z hz (box N)) k (P.err (Fibre.exponent d+5))
      (fun x => Node.charge hc hq N d u H x - window hc hq H d N s u (crop h x)) := by
  have hm := Trim.compare hq he hh hk hd hD hf hδ h hs hr h₀ hN ha h₁ h₂
  have hi := t.image (blockTable q hq m N)
  rw [block_output ht hq hz hp] at hi
  rw [← hi.moment]
  refine hm.dom fun x => ?_
  rw [Node.charge,Pi.smul_apply,smul_eq_mul,
    show crop h (lastWord b x) = lastWord b (crop h x) from rfl,
    window_read t ht hq,← read_fibre t ht hq,← mul_sub,abs_mul]
  refine mul_le_of_le_one_left (abs_nonneg _) ?_
  rw [abs_of_pos (by positivity)]
  exact inv_le_one_of_one_le₀ (by simp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Trim
end
