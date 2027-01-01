module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Translate.Projection

/-! A child test of radius n uses at most n/2+1 parent cells.
Thus adding only a constant number of sites already leaves a ring. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Translate

open Finset UniqueCFT.Report
open Recovery.Layer.Band.Tree (combine extract group le_combine)
open Recovery.Letter (Word)
open Critical.Cut (box_subset)
open Chain.Scale.Report.Gain (ReadsOn)
open Chain.Scale.Report.Gain.Carrier.Balance
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open StatisticalMechanics (mem_move)
open Actual.Update
open Actual.Update.Ring
open scoped Classical

local notation "τ" => StatisticalMechanics.move

variable {A U Z : Type} {m N n s l r a d k : ℕ} {u v : Site}
    {h : τ u (box s) ⊆ box N}
    {b : Word A m × U → Z} {P : Precision}
    {H : Layers A} {R : Finset (Fin (d+1))}

open Reference
open Chain.Scale.Report.Gain.Carrier (Decays energy)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Meet.Taylor (table)
open Real (exp)

variable [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {q z : Letters A} {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {T : Route A (Word A m)} {J : Word A m → Law U} {β : U → A}
    {G : Book (Word A m) U} {δ D c C ρ : ℝ}
    (t : Track A T J β G) (ht : T.kernel = Meet.Terminal.rule hc 0)
    (hq : ∀ S x, 0 < entries q S x) (hz : ∀ S x, 0 < entries z S x)

omit [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U] in
theorem center_reads (hm : 0 < m) (hn : n ≤ s) (f : Word A n → ℝ) :
    ReadsOn (fun i : ↥(box s) => i.val ∈ box (n/2+1))
      (small P hn f : Word (Word A m × U) s → ℝ) := by
  have h₂ : 2 ≤ width m := by unfold width; omega
  have hb : n ≤ combine (n/2+1) m := by
    have ht := Nat.mul_le_mul_left (n/2+1) h₂
    unfold combine
    omega
  intro x y he
  refine congrArg (Chain.Scale.Report.Gain.Carrier.Spin.cut _) (congrArg f
    (funext fun i => fine_read he _ ?_))
  exact box_subset hb i.property

include t ht in
theorem read_zero (H : Layers A) (hn : n ≤ N) (f : Word A n → ℝ)
    (x : Word (Word A m × U) N) :
    Fibre.response (record hq J N) (terminal (β ∘ Prod.snd)) 0 0
      ((f ∘ extract (hn.trans (le_combine N m))) ∘ Fibre.fine) x =
      posterior hc hq N 0 H (f ∘ extract hn) (lastWord β x) := by
  have he := read_fibre t ht hq H 0 (f ∘ extract (hn.trans (le_combine N m))) x
  rw [Fibre.response_zero] at he ⊢
  exact he

include t ht in
theorem predict (h : Ready P m 0 k s δ D c C ρ)
    (hh : Homogeneous q) (hp : K.push q = z) (hm : 0 < m) (hk : 0 < k)
    (hc' : 0 < c) (hC : 0 ≤ C) (hb : Display (blockTable q hq m) J β hz c C)
    (hn : n+34 ≤ s) (hn' : n ≤ s) (hs : s ≤ N)
    (H : Layers A) {f : Word A n → ℝ} (hF : Moment (table q hq (box n)) (input 0 k) 1 f) :
    Moment (table z hz (box N)) k (exp (-(ρ*s)))
      (fun x => posterior hc hq N 0 H (f ∘ extract (hn'.trans hs)) x -
        posterior hc hq s 0 H (f ∘ extract hn') (extract hs x)) := by
  have h₀ := hb.shield (box_subset hs) (by omega : 2*(n/2+1)+32 ≤ s)
  have h₁ : Shield (record hq J N) (β ∘ Prod.snd) (n/2+1) (box_subset hs)
      (P.E^(2^0*k)) := by
    intro F hb hr
    obtain ⟨G,hG⟩ := h₀ F hb hr
    refine ⟨G,fun X hX hv => (hG X hX hv).trans (le_trans ?_ h.shield)⟩
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.div_le_self _ _)) hc'.le))) hC
  have he : input 0 k = (P.reserve+1)*Fibre.order 0 k := by rw [input,h.exact]
  rw [he] at hF
  have hu := projection h.budget hk hs (restriction hq J hh hs) h₁
    (small_cut hq P hn' J hF) (extract_read hs (center_reads hm hn' f))
  have hi := t.image (blockTable q hq m N)
  rw [block_output ht hq hz hp] at hi
  rw [← hi.moment]
  refine (hu.mono h.error).dom fun x => le_of_eq (congrArg abs ?_)
  exact congrArg₂ (· - ·) (read_zero t ht hq H (hn'.trans hs) f x).symm
    (read_zero t ht hq H hn' f (extract hs x)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Translate
end
