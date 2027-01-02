module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Shift.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Trim.Ready
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Ring.Split
import Mathlib.Tactic.Linarith

/-! Reserving a fixed enlargement factor gives simultaneous shields for the original large box and the smaller translated box. The per-cell test can use any independent layers with the same decay budget. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Shift

open Finset Reference UniqueCFT.Report
open Recovery.Layer.Band.Tree (combine extract group le_combine child)
open Recovery.Letter (Word)
open Critical.Cut (box_subset)
open Chain.Scale.Report.Gain (ReadsOn)
open Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Carrier.Balance
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open StatisticalMechanics (mem_move)
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Update
open Actual.Update.Ring
open Actual.Ancestor.Marginal
open Meet.Taylor (table)
open Real (exp)
open scoped Classical

local notation "τ" => StatisticalMechanics.move

variable {A U : Type} {m N n s r d k : ℕ} {u : Site}
    {P : Precision} {H V : Layers A} {δ D : ℝ}
open Actual.Ancestor.Marginal.Slide (image turn Fits port)
open Actual.Ancestor.Marginal.Trim (pull stem_cut limited_cut stem bud bud_read limited limited_full)
open Meet.Taylor (kernel)
open PowerSeries (coeff)
variable [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {q z : Letters A} {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {T : Tier.Route A (Word A m)} {J : Word A m → Law U} {b : U → A}
    {G : Book (Word A m) U}
    (t : Track A T J b G) (ht : T.kernel = Meet.Terminal.rule hc 0)
    (hq : ∀ S x, 0 < entries q S x) (hz : ∀ S x, 0 < entries z S x)
variable {a : ℕ} {c C ρ : ℝ}

theorem clearance (m : ℕ) (ha : 8 ≤ a) (s : ℕ) :
    combine (a*s) m ≤ combine (2*s) (a*(m+1)) := by
  have h₁ : a*width m ≤ 2*width (a*(m+1)) := by
    unfold width
    nlinarith
  have h₂ : m ≤ a*(m+1) := (Nat.le_succ m).trans (Nat.le_mul_of_pos_left _ (by omega))
  refine Nat.add_le_add ?_ h₂
  rw [mul_comm a s,mul_comm 2 s,mul_assoc,mul_assoc]
  exact Nat.mul_le_mul_left s h₁

set_option maxHeartbeats 800000 in
include t ht in
theorem precise (p : Ready P (a*(m+1)) d k s δ D c C ρ)
    (hb : Display (blockTable q hq m) J b hz c C)
    (hh : Homogeneous q) (hp : K.push q = z)
    (hk : 0 < k) (hd : 0 < δ) (hc' : 0 < c) (hC : 0 ≤ C)
    (hf : Decays q (input d k) δ D H) (hv : Decays q (input d k) δ D V)
    (ha : 8 ≤ a) (hs : 1 ≤ s) (hu : u ∈ box s)
    (h : τ u (box s) ⊆ box (a*s))
    (hfine : τ (width m • u) (box (combine s m)) ⊆ box (combine (a*s) m)) :
    Moment (table z hz (box (a*s))) k (exp (-(ρ*s)))
      (fun x => moved hc hq d H V hfine x - Fold.Potential.mixed hc hq s d H V (crop h x)) := by
  have hN := p.panel.lower (clearance m ha s)
  have h₀ := cover_start d s
  have h₈ : 8*s ≤ a*s := Nat.mul_le_mul_right _ ha
  have hs' : s ≤ a*s := by omega
  have hbase (M : ℕ) : Shields P (b ∘ Prod.snd) (record hq J M) d k (Update.Ring.start d s) :=
    fun i => hb.annuli hc' hC p.guard p.shield d M i.val (Nat.le_of_lt_succ i.isLt)
  obtain ⟨e,he⟩ := Slide.exists_fits h hs'
  have h₁ : Shields P (b ∘ Prod.snd) (image (record hq J (a*s)) e) d k (Update.Ring.start d s) := by
    intro i hi
    obtain ⟨_,_,hi',_⟩ := guard p.guard (Nat.le_of_lt_succ i.isLt) h₀
    have hg := move_inside (neg_inside (box_subset hs' hu)) (le_refl (a*s+a*s))
    have hh' := box_subset (hi'.trans (by omega : s ≤ a*s+a*s))
    exact he.shield hg hi hh' (by omega) hi' (history_crop hq hh hg J) (hbase (a*s+a*s) i hh')
  have hx : input d k = (P.reserve+1)*Fibre.order d k := by rw [input,p.exact]
  rw [hx] at hf hv
  exact (localized t ht hq hz he hh hp hk hd p.large hf hv p.tail h hs' p.guard h₀ hN
    p.budget h₁ (hbase s) (box_subset (by omega) hu) h₈ (by omega) hfine).mono p.error

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Shift
end
