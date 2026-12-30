module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Shield.Paid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Actual
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell
import Mathlib.Tactic.Linarith

/-! Both endpoints can use their own projected prices before the
finite-volume covariance passes to the physical tilted law. A remote
increase of the source uses only the inner endpoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame

open Critical Filter NonGaussian MeasureTheory StatisticalMechanics Real Stress.Fixed
open QFTInfra.Foundation (Point)
open Price (Paid)

variable {F : Frame} {I J : Finset Site} {X Y : Observable} {M N ε : ℝ} {f g : Point 2 → ℝ}
    {R d : ℕ}

def covariance (F : Frame) (f : Point 2 → ℝ) (X Y : Observable) :=
  F.mean f (X*Y) - F.mean f X * F.mean f Y

theorem paid_mean (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ)
    (hf : CompactSource f) (h : 0 ≤ f) (hp : Paid I (F.site f) X M) :
    |F.mean f X| ≤ M := by
  refine le_of_tendsto (mean_tendsto hν hρ hf h hp.bounded hp.support).abs ?_
  filter_upwards [eventually_subset_box I] with n hn using hp.mean_bound hn

theorem paid_covariance (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ)
    (hf : CompactSource f) (h : 0 ≤ f)
    (hs : ∀ᶠ Ω : Finset Site in atTop, Shield.Screened Ω (F.site f) R d ε)
    (hi : I ⊆ box R) (hj : Disjoint J (box d))
    (hp : Paid I (F.site f) X M) (hq : Paid J (F.site f) Y N) :
    |F.covariance f X Y| ≤ ε * M * N := by
  have ht : Tendsto box atTop atTop := tendsto_atTop.2 eventually_subset_box
  have he : DependsOn (X*Y) (↑(I ∪ J) : Set Site) := fun _ _ e => congrArg₂ (· * ·)
    ((hp.support.mono (Finset.coe_subset.mpr Finset.subset_union_left)) e)
    ((hq.support.mono (Finset.coe_subset.mpr Finset.subset_union_right)) e)
  have ha := mean_tendsto hν hρ hf h hp.bounded hp.support
  have hb := mean_tendsto hν hρ hf h hq.bounded hq.support
  have hc := mean_tendsto hν hρ hf h (hp.bounded.mul hq.bounded) he
  refine le_of_tendsto (hc.sub (ha.mul hb)).abs ?_
  filter_upwards [ht.eventually hs,eventually_subset_box I,eventually_subset_box J]
    with n hn hI hJ using hn.paid hp hq hI hJ hi hj

theorem paid_change_source (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ)
    (hf : CompactSource f) (hg : CompactSource g) (h : 0 ≤ f) (he : f ≤ g)
    (hs : ∀ᶠ Ω : Finset Site in atTop, Shield.Screened Ω (F.site f) R d ε)
    (hi : I ⊆ box R) (hp : Paid I (F.site f) X M)
    (hm : ∀ x, ‖x‖ ≤ d / exp F.t + (F.ρ + exp (-F.t)) → g x = f x) :
    |F.mean g X - F.mean f X| ≤ ε * M := by
  have ht : Tendsto box atTop atTop := tendsto_atTop.2 eventually_subset_box
  have ha := mean_tendsto hν hρ hf h hp.bounded hp.support
  have hb := mean_tendsto hν hρ hg (h.trans he) hp.bounded hp.support
  have hv : 0 ≤ F.site (g-f) := site_nonneg hρ (sub_nonneg.mpr he)
  have hw : ∀ z ∈ box d, F.site (g-f) z = 0 := by
    intro z hz
    apply site_eq_zero hρ
    intro x hx
    have hh := dist_triangle x (F.position z) 0
    rw [dist_zero_right,dist_zero_right,dist_comm x,position_norm] at hh
    rw [Pi.sub_apply,sub_eq_zero]
    have hl := div_le_div_of_nonneg_right (mem_box_norm.mp hz) (exp_pos F.t).le
    exact hm x (by linarith only [hh,hx,hl])
  refine le_of_tendsto (hb.sub ha).abs ?_
  filter_upwards [ht.eventually hs,eventually_subset_box I] with n hn hI
  have hk := hn.change X M (hp.charged_left hI hi) (F.site (g-f)) hv hw
  rw [site_sub hρ hg.integrable hf.integrable,add_comm (F.site f),sub_add_cancel] at hk
  exact hk

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame
end
