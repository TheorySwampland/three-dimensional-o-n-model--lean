module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Remove.Enlarge
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Combine the annular errors and the macroscopic gap estimate. Both use the same projection at the last guard. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail

open Filter MeasureTheory Real Set Critical NonGaussian
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame Rate Pricing PositiveSource CompactSource Edge cut cut_one cut_zero cut_mem)
open Equator.Quiet.Profile.Price (Paid Hole)
open QFTInfra.Foundation (Point radius)
open Stress.Fixed (Observable)
open Expansion (Series Schedule Segment Line affine raw adjusted weighted response)
open scoped Topology
open Stress.Fixed
open QFTInfra.LatticeMaximalCorrelation (shift)
open Equator.Quiet.Profile.Insertion (dyadic dyadicCost dyadicCost_ge)
open Outer (hole index)
open Band (Thin Guard Allow)
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {F : Frame} {B C D E K L M N R T H A q b d p a l r x u v w ε σ κ t : ℝ}
    {f g ω : Point 2 → ℝ} {z : Site} {P : Pricing F.ν B}
    {S : Schedule F.ν B}


namespace Remove

variable {X Y : Observable} {J W G R₀ : ℝ}

structure Charged (F : Frame) (f : Point 2 → ℝ) (z : Site) (X : Observable)
    (K R : ℝ) : Prop where
  here : Paid (F.region 0 (1/10^9)) (F.site f) X K
  inner : ∀ s ≥ (1:ℝ), Paid (F.region 0 (1/10^9))
    (F.site (F.removed s 0 (Outer.field F R z f))) X K

structure Chain (F : Frame) (f : Point 2 → ℝ) (z : Site) (Y : Observable)
    (B M R A C N ε D J p : ℝ) : Prop extends Range F f z Y B M R A C N ε where
  mass : F.mass f ≤ J
  unit : 1 ≤ J
  distant : Distant F R Y (R^(-3+2*ε))
  support : DependsOn Y (box (index F R) : Set Site)
  price : prediction Y (index F R) ≤ R^(-3+2*ε)
  fine : F.ρ ≤ 1/10^10
  outer : ∃ R₀, R₀ ≤ exp F.t ∧ R₀ ≤ R ∧ Outer.Estimate F.ν p D R₀

namespace Chain

variable (h : Chain F f z Y B M R A C N ε D J p)

include h

theorem last (hx : Charged F f z X K R) :
    |F.mean f (X * F.mask (hole R) z f (shift z Y))| ≤
      D*K*J*C*R^(-3+2*ε)*R^(-p) := by
  have hm : M ≤ B := (le_mul_of_one_le_right h.nonneg
    (one_le_rpow (by norm_num) (by norm_num))).trans h.high
  have ht : Thin B f := fun x => (h.thin x).trans
    (mul_le_mul_of_nonneg_right hm (by positivity))
  have hh : Outer.Window F R z f X Y B K J C (R^(-3+2*ε)) :=
    ⟨h.source,h.mass,h.unit,h.large,hx.inner,
      fun _ hs _ hw _ hd => Band.inner h.allow h.time h.smooth
        (h.source.blank F (hole R) z) (ht.blank h.source F _ _) hs hw hd,
      h.distant,h.support,h.price⟩
  obtain ⟨R₀,h₀,h₁,ho⟩ := h.outer
  have he := ho (F := F) rfl ⟨h.smooth.1,h.fine⟩ h₀ z
  rw [h.distance] at he
  have hv := Frame.mass_one h.law.free h.smooth.1 h.source.toCompactSource h.source.nonneg
  change |Expansion.raw F f _ / F.mass f| ≤ _
  rw [abs_div,abs_of_pos (zero_lt_one.trans_le hv),mul_comm X,
    Expansion.remove_left h.smooth.1 h.source.toCompactSource,mul_comm _ X]
  exact (div_le_self (abs_nonneg _) hv).trans (he h₁ hh)

theorem joint (hx : Charged F f z X (R^(2*ε)) R) :
    |F.mean f (X * shift z Y)| ≤
      cost A C N ε * R^(-(17/4:ℝ)+5*ε) + D*J*C*R^(-3+4*ε-p) := by
  have hr := zero_lt_one.trans_le h.toRange.big
  have ha := h.toRange.enlarge hx.here
  have hb := h.last hx
  refine (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub ..).trans ha)).trans
    (add_le_add (le_of_eq ?_) (hb.trans_eq ?_))
  · rw [mul_assoc,← rpow_add hr]
    congr 2
    ring
  · rw [show -3+4*ε-p = 2*ε + (-3+2*ε) + -p by ring,rpow_add hr _ (-p),rpow_add hr (2*ε)]
    ring

end Chain

def Small (A C N ε D J p R : ℝ) :=
  cost A C N ε * R^(-(17/4:ℝ)+5*ε) + D*J*C*R^(-3+4*ε-p) ≤ R^(-4-16*ε) ∧
  (R^(-4-16*ε) + R^(2*ε)*R^(-4-16*ε))*J^2 ≤ R^(-4-12*ε)

theorem small (hε : ε ∈ Ioc (0:ℝ) (1/1000)) (hp : 1+30*ε ≤ p) (A C N D J : ℝ) :
    ∀ᶠ R : ℝ in atTop, Small A C N ε D J p R := by
  filter_upwards [eventually_gt_atTop (0:ℝ),
    add_bounds (show -(17/4:ℝ)+5*ε < -4-16*ε by linarith only [hε.2])
      (show -3+4*ε-p < -4-16*ε by linarith only [hp,hε.1]) (cost A C N ε) (D*J*C),
    add_bounds (show -4-16*ε < -4-12*ε by linarith only [hε.1])
      (show 2*ε+(-4-16*ε) < -4-12*ε by linarith only [hε.1]) (J^2) (J^2)]
    with R hr h₁ h₂
  exact ⟨h₁,by rw [rpow_add hr (2*ε)] at h₂; linarith only [h₂]⟩

theorem Charged.unit (F : Frame) (f : Point 2 → ℝ) (z : Site) (R : ℝ) (hk : 1 ≤ K) :
    Charged F f z 1 K R := by
  have h : ∀ g : Point 2 → ℝ, Paid (F.region 0 (1/10^9)) (F.site g) 1 K := by
    intro g
    apply Paid.direct (.of_continuous continuous_const) (fun _ _ _ => rfl)
    intro D _
    change Price.mean D (F.site g) (fun _ => |(1:ℝ)|) ≤ K
    simp only [abs_one,Price.mean_eq,one_mul,Price.mass]
    exact (div_self_le_one _).trans hk
  exact ⟨h _,fun _ _ => h _⟩

theorem covariance (h : Chain F f z Y B M R A C N ε D J p)
    (hx : Charged F f z X (R^(2*ε)) R) (hs : Small A C N ε D J p R) :
    |Source.Insertion.cov F f X (shift z Y)| * J^2 ≤ R^(-4-12*ε) := by
  have hv := h.toRange.big
  have hu := h.joint (Charged.unit F f z R (one_le_rpow hv (mul_nonneg (by norm_num) h.positive.le)))
  rw [one_mul] at hu
  have hm := Frame.paid_mean h.law.free h.smooth.1 h.source.toCompactSource h.source.nonneg hx.here
  rw [Source.Insertion.cov]
  refine le_trans (mul_le_mul_of_nonneg_right
    ((abs_sub ..).trans (add_le_add ((h.joint hx).trans hs.1) ?_)) (sq_nonneg J)) hs.2
  rw [abs_mul]
  exact mul_le_mul hm (hu.trans hs.1) (abs_nonneg _) (by positivity)

end Remove

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail
end
