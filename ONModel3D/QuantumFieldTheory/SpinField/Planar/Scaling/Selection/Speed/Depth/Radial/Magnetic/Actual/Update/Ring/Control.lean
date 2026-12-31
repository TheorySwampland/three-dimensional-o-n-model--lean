module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Ring.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Ring.Resolution
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Expansion.Annulus
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Ring.Split

/-! Pass from the common precision estimate to exponential localization
of each potential order and each posterior order on normalized tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Ring

open Finset Reference UniqueCFT.Report
open Recovery.Layer.Band.Tree (combine extract)
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Carrier (Decays)
open Chain.Scale.Report.Gain.Carrier.Balance
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Meet.Taylor (table)
open Real (exp)
open scoped Classical

def input (d k : ℕ) := (reserve d+1)*Fibre.order d k

theorem input_pos (d : ℕ) {k : ℕ} (hk : 0 < k) : 0 < input d k :=
  Nat.mul_pos (Nat.succ_pos _) (Fibre.order_pos _ hk)

variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m N k d s : ℕ} {P : Precision} {δ D c C ρ : ℝ} {H : Layers A}
    {q z : Letters A} {K : Channel (width m) A}
    {hc : Meet.Mixing.Interior K}
    {hq : ∀ S x, 0 < entries q S x} {hz : ∀ S x, 0 < entries z S x}

def Accurate (hc : Meet.Mixing.Interior K) (hq : ∀ S x, 0 < entries q S x)
    (hz : ∀ S x, 0 < entries z S x) (H : Layers A) (d k s : ℕ) (ρ : ℝ) : Prop :=
  ∀ N (h : s ≤ N), N ≤ 2*s →
    Moment (table z hz (box N)) k (exp (-(ρ*s)))
      (fun x => potential hc hq N d H x - potential hc hq s d H (extract h x)) ∧
    ∀ n, span d*n ≤ s → ∀ (hn : n ≤ s) (f : Word A n → ℝ),
      Moment (table q hq (box n)) (input d k) 1 f →
    Moment (table z hz (box N)) k (exp (-(ρ*s)))
      (fun x => posterior hc hq N d H (f ∘ extract (hn.trans h)) x -
        posterior hc hq s d H (f ∘ extract hn) (extract h x))

variable {U : Type} [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {R : Route A (Word A m)} {L : Word A m → Law U} {b : U → A}
    {G : Book (Word A m) U}

omit [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U] [Nonempty A] in
theorem Ready.shields (h : Ready P m d k s δ D c C ρ)
    (hd : Display (blockTable q hq m) L b hz c C) (hc : 0 < c) (hC : 0 ≤ C) (N : ℕ) :
    Shields P (b ∘ Prod.snd) (record hq L N) d k (start d s) :=
  fun i => hd.annuli hc hC h.guard h.shield d N i.val (Nat.le_of_lt_succ i.isLt)

theorem Ready.accurate (a : Ready P m d k s δ D c C ρ)
    (t : Track A R L b G) (hR : R.kernel = Meet.Terminal.rule hc 0)
    (hh : Homogeneous q) (ht : K.push q = z)
    (hk : 0 < k) (hδ : 0 < δ) (hc' : 0 < c) (hC : 0 ≤ C)
    (hd : Display (blockTable q hq m) L b hz c C)
    (hf : Decays q (input d k) δ D H) :
    Accurate hc hq hz H d k s ρ := by
  intro N h hN
  have hp := a.panel.lower (combine_mono m hN)
  have h₁ := a.shields hd hc' hC N
  have h₂ := a.shields hd hc' hC s
  have he : input d k = (P.reserve+1)*Fibre.order d k := by rw [input,a.exact]
  rw [he] at hf
  refine ⟨(field t hR hq hz hh ht hk hδ a.large hf a.tail h a.guard
    (cover_start _ _) hp a.budget h₁ h₂).mono a.error,?_⟩
  intro n hn hn' f hF
  rw [he] at hF
  exact (test t hR hq hz hh ht hk hδ a.large hf a.tail h a.guard
    (cover_start _ _) hp a.budget h₁ h₂
    ((Nat.le_div_iff_mul_le (span_pos d)).mpr (by rw [mul_comm]; exact hn)) hn' hF).mono a.error

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Ring
end
