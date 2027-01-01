module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Guard.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Shield.Target
import Mathlib.Tactic.Linarith

/-! All wall, support and positivity conditions for a screened change on an active site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Critical NonGaussian Stress.Fixed
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame CompactSource)
open Source.Expansion (affine vary)
open Source.Lattice (Window)
open Source.Insertion (cov drift driveTest coefficient)

variable {F : Frame} {w : Window} {f g k ω b W : Point 2 → ℝ} {x : Point 2}
    {J : Site → ℝ} {i : Fin 3} {a t u v : ℝ}

open Source.Expansion (Series)
open Interpolate (Controlled Increment)
variable {C D p K L ε : ℝ}

open Equator.Quiet.Profile.Insertion (PositiveSource)
open Source.Expansion (Schedule Line)

namespace Guard

variable {B H M b l q r X p' : ℝ} {S : Schedule F.ν B} {z : Site}

open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Equator.Quiet.Profile.Insertion.Frame.Shell (δ)

variable {G : Primitive.Control} {Y : Shell F.ν B G} {R : ℝ}


open Moment.Trial (Length SourceData Budget schedule hole stage coupled source_zero regular)
open Source.Cloud (leg)
open Equator.Quiet.Profile.Insertion (cut_zero)
open Variation (Power)

variable {c : Point 2}


open Stress.Fixed.Construction.Response (mesh)
open Critical.Interaction hiding radius
open Equator.Quiet.Profile.Price (Paid)

variable {ν : Construction.Mesh.Grid.Law} {S₀ : LatticeFamily} {p₀ : RealTest}
    {O : Set (FieldLaw 2)} {n N : ℕ} {W₀ ℓ : ℝ}

structure Room (F : Frame) (Y : Shell F.ν B G) (w : Window)
    (M a q p C l H R : ℝ) (f g ω : Point 2 → ℝ) (z : Site) : Prop where
  packet : Packet F Y w M a q p C l
  pos : 0 ≤ H
  amp : 1 ≤ B
  data : SourceData f g B H
  length : Length F w ω M p R
  inner : w.a ≤ ‖F.position z‖
  outer : ‖F.position z‖ ≤ 4*w.L
  size : ‖F.position z‖ ≤ R
  budget : Budget Y C H R

namespace Room
variable (h : Room F Y w M a q p C l H R f g ω z)
include h

theorem ends (hg : Test 1 x g) (ht : t ∈ Icc (0:ℝ) 1) :
    Shelter.Ends F z x f (affine f g t) ω w.u w.v a
      (δ * Trial.radius F z) (price F R z) := by
  have hh {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) := wall h.packet h.pos h.amp h.data h.length h.inner h.outer h.size h.budget ht
  have h₀ := hh (show (0:ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩)
  rw [affine,zero_smul,add_zero] at h₀
  obtain ⟨_,hu,hv⟩ := limits h.packet
  exact ⟨h₀.1,h₀.2.1,(hh ht).1,(hh ht).2.1,h₀.2.2,fun hx =>
    fixed hg (by rwa [Frame.position_zero,dist_zero_left]) hu t,
    fun hx => fixed hg hx hv t⟩

theorem screened (hk : Shelter.Target ν S₀ p₀ O b K n N) (hν : F.ν = ν)
    (hN : (N:ℝ) ≤ l*exp F.t) (hg : Test 1 x g) (hn : 0 ≤ g)
    (ht : t ∈ Icc (0:ℝ) 1) (hW : W₀ ∈ Icc 1 (depth x))
    (hO : ∀ L : ℕ, exp F.t ≤ L → (L:ℝ) ≤ 4*W₀*exp F.t →
      law ν S₀ (probeUnit ν S₀ p₀) (mesh L) ∈ O)
    (hc : (∀ y : Point 2, ‖y‖ ≤ W₀/4 → b ≤ f y) ∨ (∀ y, dist y x ≤ W₀/4 → b ≤ f y)) :
    Shelter.Bounds F z x f (affine f g t) ω w.u w.v a (price F R z) W₀ K n := by
  have hd := clearance h.packet h.inner
  obtain ⟨_,hw,_⟩ := h.packet.common
  have hf := source_zero h.data
  have hρ := hw.ready.radius.trans hw.ready.room
  have hi := exp_le_one_iff.mpr (neg_nonpos.mpr hw.ready.time)
  have hs : F.ρ+exp (-F.t) ≤ 2 := by linarith only [hρ,hi,hw.ready.small]
  exact hk F z x f _ ω w.u w.v a _ _ _ hν hW.1 hW.2 hw.ready.time hw.ready.smooth hs
    hd.1 hd.2.1 hd.2.2.1
    (hN.trans (mul_le_mul_of_nonneg_right hd.2.2.2 (exp_pos _).le))
    h.packet.slice.size hO hc hf.toCompactSource (h.data.uniform _ ht).toCompactSource
    hf.nonneg (fun y => le_add_of_nonneg_right (mul_nonneg ht.1 (hn y)))
    (fun _ hy => away hg hy t) (h.ends hg ht)

end Room
end Guard

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
