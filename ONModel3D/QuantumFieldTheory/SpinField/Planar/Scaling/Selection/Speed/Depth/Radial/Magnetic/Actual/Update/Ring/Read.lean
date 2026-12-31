module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Ring.Compare
import Mathlib.Tactic.Positivity

/-! Use the common approximation for a finite input test of bounded
high moment, and for the central block of a potential. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Ring

open Finset Reference UniqueCFT.Report
open Recovery.Layer.Band.Tree (combine extract le_combine)
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain (ReadsOn)
open Chain.Scale.Report.Gain.Carrier (Decays energy)
open Chain.Scale.Report.Gain.Carrier.Balance
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Meet.Taylor (table kernel)
open Real (exp)
open scoped Classical

variable {A U : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {m N r k d s : ℕ} {P : Precision} {δ D : ℝ} {H : Layers A}
    {q z : Letters A} {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {R : Route A (Word A m)} {L : Word A m → Law U} {b : U → A}
    {G : Book (Word A m) U}
    (t : Track A R L b G) (hR : R.kernel = Meet.Terminal.rule hc 0)
    (hq : ∀ S x, 0 < entries q S x) (hz : ∀ S x, 0 < entries z S x)

open Chain.Scale.Report.Gain (mean_lift)
open Chain.Scale.Report.Gain.Carrier.Spin (cut cut_bound)
open Critical.Cut (box_subset)
variable {n : ℕ}

def small (P : Precision) (h : n ≤ N) (f : Word A n → ℝ) (x : Word (Word A m × U) N) :=
  cut (P.H^(0+1)) (f (extract (h.trans (le_combine N m)) (Fibre.fine x)))

omit [Nonempty A] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U] in
theorem small_cut (P : Precision) (h : n ≤ N) (L : Word A m → Law U)
    {f : Word A n → ℝ} (hf : Moment (table q hq (box n)) ((P.reserve+1)*k) 1 f) :
    Fibre.Cut P (record hq L N) k
      ((f ∘ extract (h.trans (le_combine N m))) ∘ Fibre.fine) (small P h f) := by
  refine ⟨fun x => (cut_bound (P.pow_pos (0+1)).le _).trans (P.pow_mono (by decide)),?_⟩
  have he : Image (table q hq (box (combine N m))) (table q hq (box n))
      (extract (h.trans (le_combine N m))) :=
    Image.of_mean (mean_lift hq (box_subset (h.trans (le_combine N m))))
  rw [← pow_zero P.H] at hf
  exact (((marginal hq L N).comp he).moment (fun x => f x - cut (P.H^(0+1)) (f x))).mpr
    (hf.trim.relax (by decide))

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U] in
theorem small_read (P : Precision) (h : n ≤ N) (hr : n ≤ r) (f : Word A n → ℝ) :
    ReadsOn (fun i : ↥(box N) => i.val ∈ box r)
      (small P h f : Word (Word A m × U) N → ℝ) := by
  intro x y he
  refine congrArg (cut _) (congrArg f (funext fun i => fine_read he _ ?_))
  exact box_subset (hr.trans (le_combine r m)) i.property

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U] in
theorem root_read (P : Precision) (H : Layers A) (h : r ≤ N) :
    ReadsOn (fun i : ↥(box N) => i.val ∈ box r)
      (root P H h : Word (Word A m × U) N → ℝ) := by
  intro x y he
  refine congrArg (central m r (trimLayer P H)) (funext fun i => fine_read he _ ?_)
  exact i.property

include t hR in
theorem test (hh : Homogeneous q) (ht : K.push q = z)
    (hk : 0 < k) (hd : 0 < δ) (hD : D ≤ P.H)
    (hf : Decays q ((P.reserve+1)*Fibre.order d k) δ D H)
    (he : exp (-(δ*r)) ≤ P.E)
    (h : s ≤ N) (hr : 16 ≤ r) (hs : cover d r ≤ s)
    (hN : Within P (combine N m)) (hc₀ : Fibre.Budget P d)
    (h₁ : Shields P (b ∘ Prod.snd) (record hq L N) d k r)
    (h₂ : Shields P (b ∘ Prod.snd) (record hq L s) d k r)
    (hn : n ≤ r) (hn' : n ≤ s) {f : Word A n → ℝ}
    (hF : Moment (table q hq (box n)) ((P.reserve+1)*Fibre.order d k) 1 f) :
    Moment (table z hz (box N)) k (P.err (Fibre.exponent d+5))
      (fun x => posterior hc hq N d H (f ∘ extract (hn'.trans h)) x -
        posterior hc hq s d H (f ∘ extract hn') (extract h x)) :=
  compare t hR hq hz hh ht hk hd hD hf he h hr hs hN hc₀ h₁ h₂
    (F := f ∘ extract ((hn'.trans h).trans (le_combine N m)))
    (F' := f ∘ extract (hn'.trans (le_combine s m)))
    (g := small P hn' f) (small_cut hq P (hn'.trans h) L hF)
    (small_cut hq P hn' L hF) (small_read P hn' hn f)

include t hR in
theorem field (hh : Homogeneous q) (ht : K.push q = z)
    (hk : 0 < k) (hd : 0 < δ) (hD : D ≤ P.H)
    (hf : Decays q ((P.reserve+1)*Fibre.order d k) δ D H)
    (he : exp (-(δ*r)) ≤ P.E)
    (h : s ≤ N) (hr : 16 ≤ r) (hs : cover d r ≤ s)
    (hN : Within P (combine N m)) (hc₀ : Fibre.Budget P d)
    (h₁ : Shields P (b ∘ Prod.snd) (record hq L N) d k r)
    (h₂ : Shields P (b ∘ Prod.snd) (record hq L s) d k r) :
    Moment (table z hz (box N)) k (P.err (Fibre.exponent d+5))
      (fun x => potential hc hq N d H x - potential hc hq s d H (extract h x)) := by
  have hu : r ≤ s := by have := radius_le r d; unfold cover at hs; omega
  have hv := cut_root hq L hh (Fibre.order_pos d hk) hd hD hf he (hu.trans h) hN
  rw [root_project hu h] at hv
  have h₃ := compare t hR hq hz hh ht hk hd hD hf he h hr hs hN hc₀ h₁ h₂
    hv (cut_root hq L hh (Fibre.order_pos d hk) hd hD hf he hu (hN.lower (combine_mono _ h)))
    (root_read P H hu)
  refine h₃.dom fun x => ?_
  simp only [potential,Pi.smul_apply,smul_eq_mul,← mul_sub,abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ ((d:ℝ)+1)⁻¹)]
  exact mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ (by simp))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Ring
end
