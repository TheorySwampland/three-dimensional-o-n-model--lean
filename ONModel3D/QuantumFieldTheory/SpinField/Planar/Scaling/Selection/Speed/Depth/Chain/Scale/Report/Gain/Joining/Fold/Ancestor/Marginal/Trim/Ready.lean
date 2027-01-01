module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Trim.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Ring.Physical


import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Ring.Split

/-! Choose precision at the smaller radius with enough room for the original record. The translated shield is inherited from a twice larger record. -/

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

open Slide (image Fits)

variable {c C ρ : ℝ}

theorem clearance (m : ℕ) (hN : N ≤ 16*s) :
    combine N m ≤ combine (2*s) (8*(m+1)) := by
  have h := Nat.mul_le_mul_right (width m) hN
  have h' := Nat.mul_le_mul_left s (by unfold width;omega :
    16*width m ≤ 2*width (8*(m+1)))
  rw [← mul_assoc,← mul_assoc,mul_comm s 16,mul_comm s 2] at h'
  unfold combine
  omega

variable [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {q z : Letters A} {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {T : Tier.Route A (Word A m)} {J : Word A m → Law U} {b : U → A}
    {G : Book (Word A m) U}
    (t : Track A T J b G) (ht : T.kernel = Meet.Terminal.rule hc 0)
    (hq : ∀ S x, 0 < entries q S x) (hz : ∀ S x, 0 < entries z S x)

set_option maxHeartbeats 700000 in
include t ht in
theorem precise (a : Ready P (8*(m+1)) d k s δ D c C ρ)
    (hb : Display (blockTable q hq m) J b hz c C)
    (hh : Homogeneous q) (hp : K.push q = z)
    (hk : 0 < k) (hd : 0 < δ) (hc' : 0 < c) (hC : 0 ≤ C)
    (hf : Decays q (input d k) δ D H)
    (h : τ u (box s) ⊆ box N) (hu : u ∈ box N) (hs : s ≤ N) (hN : N ≤ 16*s) :
    Moment (table z hz (box N)) k (exp (-(ρ*s)))
      (fun x => Node.charge hc hq N d u H x - window hc hq H d N s u (crop h x)) := by
  have hv := (a.panel.lower (clearance m hN))
  have h₀ := cover_start d s
  have hbase (M : ℕ) : Shields P (b ∘ Prod.snd) (record hq J M) d k (Update.Ring.start d s) :=
    fun i => hb.annuli hc' hC a.guard a.shield d M i.val (Nat.le_of_lt_succ i.isLt)
  obtain ⟨e,he⟩ := Slide.exists_fits h hs
  have h₁ : Shields P (b ∘ Prod.snd) (image (record hq J N) e) d k (Update.Ring.start d s) := by
    intro i hi
    obtain ⟨_,_,ha,_⟩ := guard a.guard (Nat.le_of_lt_succ i.isLt) h₀
    have hg := move_inside (neg_inside hu) (le_refl (N+N))
    have hh' := box_subset (ha.trans (by omega : s ≤ N+N))
    exact he.shield hg hi hh' (by omega) ha (history_crop hq hh hg J) (hbase (N+N) i hh')
  have hx : input d k = (P.reserve+1)*Fibre.order d k := by rw [input,a.exact]
  rw [hx] at hf
  exact (localized t ht hq hz he hh hp hk hd a.large hf a.tail h hs a.guard h₀ hv
    a.budget h₁ (hbase s)).mono a.error

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Trim
end
