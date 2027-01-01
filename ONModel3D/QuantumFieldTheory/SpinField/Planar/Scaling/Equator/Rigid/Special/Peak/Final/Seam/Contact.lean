module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Masked
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Use a single uniform perturbation estimate for the empty, single and double cuts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam

open Critical NonGaussian Filter Real Set MeasureTheory Stress.Fixed
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame cut kernel)
open Selection.Speed (spacing)
open QFTInfra.Foundation (Point radius)
open QFTInfra.LatticeMaximalCorrelation (shift shift_smul)
open Source.Lattice (Window)
open Source.Insertion (cov drive bulk)
open scoped Topology

variable {F G : Frame} {X Y : Observable} {u v t s a b c d L R : ℝ} {w : Window}
    {x y : Point 2} {z : Site} {f g ω ψ : Point 2 → ℝ}

open WallFilter (m Polar Reading)
open Equator.Quiet.Profile.Insertion (Rate Pricing PositiveSource)
variable {M K H J α ε q l b₁ n : ℝ}

open Price (Paid Packing bundle Hole)
open Single
open Stress.Fixed.Gap
open Stress.Fixed.Construction.WallGate
open Equator.Quiet.Profile.Insertion (CompactSource)
variable {ν : Construction.Mesh.Grid.Law} {i : ℕ} {Z W D U : Finset Site}
    {p₀ p₁ h₀ : Site → ℝ} {C B r : ℝ}

open Source.Expansion (raw)
variable {ι : Type} {b₀ : ι → Hole} {I : Finset ι} {η : ℝ}

variable {p y₀ : Hole} {E A : ℝ}

def twice (F : Frame) (u : ℝ) (f : Point 2 → ℝ) (z : Site) :=
  F.blank u z (F.blank u 0 f)

structure Contact (F G : Frame) (f g : Point 2 → ℝ) (i : ℕ) (B C H K r u : ℝ) : Prop
    extends Pair F G f g i B C H K r where
  pos : 0 < u
  time : F.t = G.t
  fine : 640 ≤ u*exp F.t
  width : F.ρ ≤ u/8
  next : G.ρ ≤ u/8
  one : ∀ z, Close F.ν i B r (F.site (F.blank u z f)) (G.site (G.blank u z g))
  two : ∀ z, Close F.ν i B r (F.site (twice F u f z)) (G.site (twice G u g z))

def Local (F : Frame) (u : ℝ) (X : Observable) (L : ℝ) :=
  IsBoundedObservable X ∧ DependsOn X (box (Count.inner (exp F.t) u) : Set Site) ∧
    prediction X (Count.inner (exp F.t) u) ≤ L

theorem Local.nonneg (h : Local F u X L) : 0 ≤ L := (prediction_nonneg ..).trans h.2.2

theorem Local.mono (h : Local F u X L) (hl : L ≤ R) : Local F u X R :=
  ⟨h.1,h.2.1,h.2.2.trans hl⟩

theorem narrow (h : 640 ≤ u*exp F.t) (hw : F.ρ ≤ u/8)
    (hp : p.n = Count.inner (exp F.t) u) : F.Fits p u := by
  have he := exp_pos F.t
  have hn := (Count.inner_bounds (show 128 ≤ u*exp F.t by linarith only [h])).2.1
  rw [Frame.Fits,hp,exp_neg,← one_div]
  apply le_trans (b := u/8 + (u/8+u/8))
  · exact add_le_add ((div_le_iff₀ he).mpr (by linarith only [hn]))
      (add_le_add hw ((div_le_iff₀ he).mpr (by linarith only [h])))
  linarith only [show 0 ≤ u from nonneg_of_mul_nonneg_left (by linarith only [h] :
    0 ≤ u*exp F.t) he]

variable (h : Contact F G f g i B C H K r u)
include h

theorem Contact.hole (hx : Local F u X L) (z : Site) :
    ∃ p : Hole, F.Fits p u ∧ G.Fits p u ∧ p.x = z ∧ p.value = shift z X ∧ p.charge ≤ L := by
  have hn := h.fine
  have hm := (Count.inner_bounds (show 128 ≤ u*exp F.t by linarith only [hn])).2.2
  have hl : 5 ≤ Count.inner (exp F.t) u := by
    exact_mod_cast (show (5:ℝ) ≤ Count.inner (exp F.t) u by linarith only [hn,hm])
  exact ⟨⟨z,_,X,hl,hx.1,hx.2.1⟩,narrow hn h.width rfl,
    narrow (h.time ▸ hn) h.next (congrArg (fun t => Count.inner (exp t) u) h.time),
    rfl,rfl,hx.2.2⟩

theorem Contact.mean (hx : Local F u X L) (z : Site) :
    Link (K*L) (2*(r*(4*C))) (F.mean f (F.mask u z f (shift z X)))
      (G.mean g (G.mask u z g (shift z X))) := by
  obtain ⟨p,hp,hq,he,hv,hc⟩ := h.hole hx z
  have hh := h.toPair.single h.pos hp hq (h.one _)
  rw [he,hv] at hh
  have hr := h.close.radius.1
  have hC := h.nonneg
  exact hh.mono (by positivity) (mul_le_mul_of_nonneg_left hc h.rate.pos.le) le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam
end
