module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Translate.Compare

/-! The same bound for an arbitrary local input paired first
with the small and then with the large posterior. -/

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

include t ht in
theorem test (hh : Homogeneous q) (hp : K.push q = z)
    (hk : 0 < k) (hd : 0 < δ) (hD : D ≤ P.H)
    (hf : Decays q ((P.reserve+1)*Fibre.order d k) δ D H)
    (he : exp (-(δ*r)) ≤ P.E)
    (h : τ u (box s) ⊆ box (2*s)) (hu : u ∈ box l) (hl : 4*l ≤ r)
    (hr : 16 ≤ r) (hs : cover d r ≤ s)
    (hN : Within P (combine (2*s) m)) (hc₀ : Fibre.Budget P d)
    (h₁ : Shields P (β ∘ Prod.snd) (record hq J (2*s)) d k r l)
    (h₂ : Shields P (β ∘ Prod.snd) (record hq J s) d k r l)
    (hn : n ≤ r) (hn' : n ≤ s) (hv : τ (width m • u) (box n) ⊆ box (2*s))
    {f : Word A n → ℝ}
    (hF : Moment (table q hq (box n)) ((P.reserve+1)*Fibre.order d k) 1 f) :
    Moment (table z hz (box (2*s))) k (P.err (Fibre.exponent d+5))
      (fun x => posterior hc hq (2*s) d H (f ∘ crop hv) x -
        posterior hc hq s d H (f ∘ extract hn') (crop h x)) :=
  compare t ht hq hz hh hp hk hd hD hf he h hu hl hr hs hN hc₀ h₁ h₂
    (F := f ∘ extract (hn'.trans (le_combine s m)))
    (g := small P hn' f) (small_cut hq P hn' J hF) (small_read P hn' hn f)

include t ht in
theorem accurate (a : Ready P m d k s δ D c C ρ)
    (hh : Homogeneous q) (hp : K.push q = z)
    (hk : 0 < k) (hd : 0 < δ) (hc' : 0 < c) (hC : 0 ≤ C)
    (hb : Display (blockTable q hq m) J β hz c C)
    (hf : Decays q (input d k) δ D H)
    (h : τ u (box s) ⊆ box (2*s)) (hu : u ∈ box l) (hl : 4*l ≤ Update.Ring.start d s)
    (hn : span d*n ≤ s) (hn' : n ≤ s) (hv : τ (width m • u) (box n) ⊆ box (2*s))
    {f : Word A n → ℝ} (hF : Moment (table q hq (box n)) (input d k) 1 f) :
    Moment (table z hz (box (2*s))) k (exp (-(ρ*s)))
      (fun x => posterior hc hq (2*s) d H (f ∘ crop hv) x -
        posterior hc hq s d H (f ∘ extract hn') (crop h x)) := by
  have he : input d k = (P.reserve+1)*Fibre.order d k := by rw [input,a.exact]
  rw [he] at hf hF
  have hh' := shields hb hc' hC a.guard hl a.shield
  exact (test t ht hq hz hh hp hk hd a.large hf a.tail h hu hl a.guard (cover_start ..)
    a.panel a.budget (hh' _) (hh' _)
    ((Nat.le_div_iff_mul_le (span_pos d)).mpr (by rw [mul_comm]; exact hn)) hn' hv hF).mono a.error

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Translate
end
