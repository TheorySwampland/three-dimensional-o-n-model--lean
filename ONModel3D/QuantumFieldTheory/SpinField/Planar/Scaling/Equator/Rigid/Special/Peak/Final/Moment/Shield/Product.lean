module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Shield.Screen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Shield.Packing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Strong.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! When the two insertions are on the same side, charge their product first. The two first moments can then use the same screen. -/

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

def envelope (F : Frame) (z : Site) (l : ℝ) :=
  box (8192*⌈8*l*exp F.t⌉₊) ∪ F.region z l

theorem left_envelope (F : Frame) (z : Site) (l : ℝ) : F.region 0 l ⊆ envelope F z l := by
  rw [Frame.origin_region]
  exact (Critical.Cut.box_subset (by omega : ⌈8*l*exp F.t⌉₊ ≤ 8192*⌈8*l*exp F.t⌉₊)).trans
    Finset.subset_union_left

theorem product_change (hs : Screen F f t R d ε) (hν : IsFreeBoundaryState betaChi F.ν)
    (hr : 0 < F.ρ) (hf : CompactSource f) (hg : CompactSource g) (h : 0 ≤ f) (he : f ≤ g)
    (hi : Opposite t R d (F.site (g-f)) (envelope F z l))
    (hp : Shield.Packing K n) (hn : n ≤ ⌈8*l*exp F.t⌉₊)
    (hl : 0 < l) (ht : 1 ≤ l*exp F.t) (hz : 10^7*l ≤ ‖F.position z‖)
    (hx : Paid (F.region 0 l) (F.site f) X U) (hy : Paid (F.region z l) (F.site f) Y U)
    (hx' : Paid (F.region 0 l) (F.site g) X U) :
    |cov F g X Y - cov F f X Y| ≤ ε*((K+2)*U^2) := by
  have hc := hp.mul hn (Frame.site_nonneg hr h) (Frame.origin_region F l).subset
    (Source.Strong.apart hl ht hz) hx hy
  have h₀ := hs.change hν hr hf hg h he hi hc
  have h₁ := hs.change hν hr hf hg h he (hi.mono (left_envelope F z l)) hx
  have h₂ := hs.change hν hr hf hg h he (hi.mono Finset.subset_union_right) hy
  have ha := Frame.paid_mean hν hr hg (h.trans he) hx'
  have hb := Frame.paid_mean hν hr hf h hy
  rw [cov,cov]
  rw [show F.mean g (X*Y) - F.mean g X * F.mean g Y -
      (F.mean f (X*Y)-F.mean f X * F.mean f Y) =
      F.mean g (X*Y) - F.mean f (X*Y) - (F.mean g X * (F.mean g Y-F.mean f Y) +
        (F.mean g X-F.mean f X) * F.mean f Y) by ring]
  have h₃ := add_le_add (mul_le_mul ha h₂ (abs_nonneg _) hx.nonneg)
    (mul_le_mul h₁ hb (abs_nonneg _) ((abs_nonneg _).trans h₁))
  rw [← abs_mul,← abs_mul] at h₃
  refine (abs_sub ..).trans ((add_le_add h₀ ((abs_add_le ..).trans h₃)).trans_eq ?_)
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Shelter
end
