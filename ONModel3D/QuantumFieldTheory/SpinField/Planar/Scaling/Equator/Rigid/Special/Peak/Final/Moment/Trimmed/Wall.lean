module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Trimmed.Target
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Guard.Rough
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Shield.Curvature
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The positive floor inside the shortened window insulates
the original pair. Its scalar legs are exactly the same inside
the common collar. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Critical NonGaussian Real Set Stress.Fixed
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion (Frame)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Source.Lattice (Window)


namespace Trimmed

open Source.Expansion (Series)
open Interpolate (Controlled Increment)
open Equator.Quiet.Profile.Insertion (CompactSource)
open QFTInfra.Foundation (Point)

variable {F : Frame} {w v : Window} {f f' g ω : Point 2 → ℝ} {J : Site → ℝ}
    {i : Fin 3} {a C K p D : ℝ}
open Source.Expansion (affine)
open Source.Insertion (coefficient)
open Equator.Quiet.Profile.Insertion (cut cut_one cut_zero)

variable {R E ℓ M H U Z α L q B l e : ℝ} {z : Site} {n j m k : ℕ}
    {c x : Point 2}

open Source.Cloud (leg)
open Source.Insertion (cov)
open Equator.Quiet.Profile.Price (Paid)
open Equator.Quiet.Profile.Insertion.Frame.Shell (δ)

variable {G : Primitive.Control} {Y : Shell F.ν B G}
variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {ψ : RealTest}
    {O : Set (FieldLaw 2)} {N : ℕ} {W b t u : ℝ}

structure Protected (F : Frame) (w : Window) (f f' : Point 2 → ℝ) (ℓ Z : ℝ) (j : ℕ) : Prop where
  size : 10^8 ≤ ℓ
  common : ∀ y : Point 2, ‖y‖ ≤ ℓ/4 → f y = f' y
  split : ∀ z : Site, w.a ≤ ‖F.position z‖ →
    let r := δ * Trial.radius F z
    (100*√ℓ ≤ ‖F.position z‖ → Shelter.Split F z f' f r (Z/ℓ^j)) ∧
    (‖F.position z‖ ≤ 100*√ℓ → ∀ (X Y : Observable) (U : ℝ),
      Paid (F.region 0 r) (F.site f') X U → Paid (F.region z r) (F.site f') Y U →
      Paid (F.region 0 r) (F.site f) X U → |cov F f X Y - cov F f' X Y| ≤ Z/ℓ^j*U^2)

theorem protected_field (h : Packet F Y w M a q p C l)
    (he : Shelter.Exterior ν S ψ O b Z W j N) (hν : F.ν = ν)
    (hn : (N:ℝ) ≤ l*exp F.t) (hv : Shelter.Visit ν S ψ O F ℓ)
    (hl : 10^8 ≤ ℓ) (hw : W ≤ ℓ) (hf : CompactSource f) (hf' : CompactSource f')
    (hp : 0 ≤ f') (hc : ∀ y, ‖y‖ ≤ ℓ/4 → b ≤ f' y)
    (hm : f' ≤ f) (hi : ∀ y, ‖y‖ ≤ ℓ/4 → f y = f' y) :
    Protected F w f f' ℓ Z j := by
  refine ⟨hl,hi,?_⟩
  intro z hz
  have hd := Guard.clearance h hz
  obtain ⟨_,hr,_⟩ := h.common
  have hρ := hr.ready.radius.trans hr.ready.room
  have ha := exp_le_one_iff.mpr (neg_nonpos.mpr hr.ready.time)
  have hs : F.ρ+exp (-F.t) ≤ 2 := by linarith only [hρ,ha,hr.ready.small]
  exact he F z f' f _ ℓ hν hw hr.ready.time hr.ready.smooth hs hd.1 hd.2.1 hd.2.2.1
    (hn.trans (mul_le_mul_of_nonneg_right hd.2.2.2 (exp_pos _).le))
    hv hc hf' hf hp hm hi

theorem gap (hl : 10^8 ≤ ℓ) : 100*√ℓ+4 ≤ ℓ/4 := by
  have hh : 10^4 ≤ √ℓ := le_sqrt_of_sq_le ((by norm_num :
    ((10:ℝ)^4)^2 ≤ 10^8).trans hl)
  have ht := mul_le_mul_of_nonneg_right hh (sqrt_nonneg ℓ)
  rw [← sq,sq_sqrt ((by norm_num : (0:ℝ) ≤ 10^8).trans hl)] at ht
  linarith only [ht,hl]

theorem same_leg (h : Protected F w f f' ℓ Z j) (hu : u ∈ Ioc (0:ℝ) 1)
    (hz : ‖F.position z‖ ≤ 100*√ℓ) :
    leg F a u z f ω = leg F a u z f' ω := by
  have hh : F.removed u z f = F.removed u z f' := by
    funext y
    rw [Frame.removed,Frame.removed]
    rcases le_or_gt ‖y‖ (ℓ/4) with hy | hy
    · rw [h.common _ hy]
    have ht : 4*u ≤ ‖y - F.position z‖ := by
      linarith only [norm_sub_norm_le y (F.position z),hy,hz,gap h.size,hu.2]
    rw [cut_zero hu.1 ht,mul_zero,mul_zero]
  unfold leg Frame.insert
  rw [hh,h.common _ (by linarith only [hz,gap h.size] : ‖F.position z‖ ≤ ℓ/4)]

end Trimmed
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
