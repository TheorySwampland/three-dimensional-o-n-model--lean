module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Shield.Center
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The lattice convolution of a perturbation in a unit ball is supported within three units of its sensor. This keeps the perturbation on the appropriate side of a screen. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Shelter

open Filter MeasureTheory Real Critical NonGaussian Stress.Fixed
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame CompactSource)
open Equator.Quiet.Profile.Price (Paid)
open QFTInfra.Foundation (Point)
open Source.Cloud (leg)
open Source.Insertion (cov)
open scoped Classical
open StatisticalMechanics
open Equator.Quiet.Profile.Price (Charged mean weight)


variable {Ω D I J : Finset Site} {a v : Site → ℝ} {X Y : Observable} {M N ε : ℝ}
    {R d : ℕ} {t : Site}
variable {F : Frame} {f g : Point 2 → ℝ}
variable {z : Site} {x : Point 2} {ω : Point 2 → ℝ} {u w b l U K : ℝ} {n : ℕ}
variable {A r W : ℝ} {p : Point 2}

theorem localized (hr : 0 < F.ρ) (hs : F.ρ + exp (-F.t) ≤ 2)
    (he : ∀ y, 1 < dist y x → g y = f y) {i : Site}
    (hi : 3 < dist (F.position i) x) : F.site (g-f) i = 0 := by
  refine Frame.site_eq_zero hr fun y hy => ?_
  rw [Pi.sub_apply,he y,sub_self]
  linarith only [hs,hy,hi,dist_triangle (F.position i) y x]

theorem increase_inside (hr : 0 < F.ρ) (hs : F.ρ + exp (-F.t) ≤ 2)
    (he : ∀ y, 1 < dist y x → g y = f y) (ht : dist (F.position t) x ≤ 1)
    (hR : 4 * exp F.t ≤ R) : ∀ i ∉ box R, moved (-t) (F.site (g-f)) i = 0 := by
  intro i hi
  rw [moved,neg_neg]
  refine localized hr hs he (lt_of_not_ge fun h => hi ?_)
  apply (mem_move t i).mp
  refine (F.moved_iff ..).mpr (le_trans (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le) hR)
  linarith only [h,ht,dist_triangle_right (F.position (t+i)) (F.position t) x]

theorem increase_outside (hr : 0 < F.ρ) (hs : F.ρ + exp (-F.t) ≤ 2)
    (he : ∀ y, 1 < dist y x → g y = f y) (ht : dist (F.position t) p ≤ 1)
    (hd : (d:ℝ) ≤ A*exp F.t) (hx : A+4 < dist p x) :
    ∀ i ∈ box d, moved (-t) (F.site (g-f)) i = 0 := by
  intro i hi
  rw [moved,neg_neg]
  refine localized hr hs he ?_
  have h₁ := le_of_mul_le_mul_right
    (((F.moved_iff ..).mp ((mem_move t i).mpr hi)).trans hd) (exp_pos _)
  linarith only [h₁,hx,ht,dist_triangle_left p x (F.position (t+i)),
    dist_triangle (F.position (t+i)) (F.position t) p]

theorem site_floor (hr : 0 < F.ρ) (hs : F.ρ + exp (-F.t) ≤ 2)
    (hf : CompactSource f) (hb : ∀ y, dist y p ≤ W/4 → b ≤ f y)
    (ht : dist (F.position t) p ≤ 1) (hd : (d:ℝ) ≤ A*exp F.t) (hu : A+3 ≤ W/4)
    {i : Site} (hi : i ∈ box d) : b * F.cellUnit ≤ moved (-t) (F.site f) i := by
  rw [moved,neg_neg]
  refine Frame.le_site hr hf.integrable fun y hy => hb y ?_
  have h₁ := le_of_mul_le_mul_right
    (((F.moved_iff ..).mp ((mem_move t i).mpr hi)).trans hd) (exp_pos _)
  linarith only [h₁,hy,ht,hu,hs,dist_triangle_left y p (F.position (t+i)),
    dist_triangle (F.position (t+i)) (F.position t) p]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Shelter
end
