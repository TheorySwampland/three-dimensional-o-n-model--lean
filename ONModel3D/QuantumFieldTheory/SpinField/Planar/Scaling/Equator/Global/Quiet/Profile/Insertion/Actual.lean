module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Price.Partition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Fourth.Window

/-! Local Borel readings and compact sources pass from finite free
volumes to the physical law. Source holes can be evaluated against
the original partition function without increasing their bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion

open Filter NonGaussian MeasureTheory StatisticalMechanics Real Set
open Stress.Fixed Stress.Fixed.Gap
open QFTInfra.Foundation (Point)
open scoped Topology

structure CompactSource (f : Point 2 → ℝ) : Prop where
  integrable : Integrable f
  compact : HasCompactSupport f

namespace Frame

variable {F : Frame} {f g : Point 2 → ℝ} {X : Observable} {D S : Finset Site}

def mass (F : Frame) (f : Point 2 → ℝ) := ∫ σ, F.weight f σ ∂F.ν.toMeasure

def read (F : Frame) (f g : Point 2 → ℝ) (X : Observable) :=
  (∫ σ, X σ * F.weight g σ ∂F.ν.toMeasure) / F.mass f

theorem free_tendsto (hν : IsFreeBoundaryState betaChi F.ν)
    (hx : IsBoundedObservable X) (hs : DependsOn X (S : Set Site)) :
    Tendsto (fun n => ∫ σ, X σ ∂(Report.freeLaw (box n)).toMeasure)
      atTop (𝓝 (∫ σ, X σ ∂F.ν.toMeasure)) := by
  have hν' := (isFreeBoundaryState_iff_tendsto _ _ (fun _ => exterior 0)).mp hν
  obtain ⟨B,hb⟩ := hx.2
  have hb' (η) : ‖Fourth.pull S X η‖ ≤ B := (Real.norm_eq_abs _).le.trans (hb _)
  simpa only [Fourth.pull_eq hs,Report.freeLaw] using
    tendsto_volume_window tendsto_const_nhds eventually_subset_box hν'
      (Fourth.measurable_pull hx.1) hb'

theorem covered_weight (hρ : 0 < F.ρ) (hf : CompactSource f) :
    IsBoundedObservable (F.weight f) := by
  obtain ⟨D,hd⟩ := F.covers_compact hf.compact
  rw [hd.weight_eq hρ hf.integrable]
  exact Price.weight_bounded ..

theorem weight_eventually (hρ : 0 < F.ρ) (hf : CompactSource f) :
    ∀ᶠ n in atTop, F.weight f = Price.weight (box n) (F.site f) ∧
      ∀ x ∉ box n, F.site f x = 0 := by
  obtain ⟨D,hd⟩ := F.covers_compact hf.compact
  filter_upwards [eventually_subset_box D] with n hn
  exact ⟨(hd.mono hn).weight_eq hρ hf.integrable,(hd.mono hn).site_support hρ⟩

theorem mass_tendsto (hν : IsFreeBoundaryState betaChi F.ν)
    (hρ : 0 < F.ρ) (hf : CompactSource f) :
    Tendsto (fun n => Price.mass (box n) (F.site f)) atTop (𝓝 (F.mass f)) := by
  obtain ⟨D,hd⟩ := F.covers_compact hf.compact
  refine (free_tendsto hν (covered_weight hρ hf) (hd.weight_support hρ hf.integrable)).congr' ?_
  filter_upwards [weight_eventually hρ hf] with n hn
  rw [hn.1]
  rfl

theorem mass_mono (hν : IsFreeBoundaryState betaChi F.ν)
    (hρ : 0 < F.ρ) (hf : CompactSource f) (hg : CompactSource g) (h : 0 ≤ f) (he : f ≤ g) :
    F.mass f ≤ F.mass g := by
  refine le_of_tendsto_of_tendsto (mass_tendsto hν hρ hf) (mass_tendsto hν hρ hg) ?_
  filter_upwards [weight_eventually hρ hf,weight_eventually hρ hg,
    eventually_subset_box {0}] with n hn hm h₀
  exact Price.mass_mono ⟨0,h₀ (Finset.mem_singleton_self _)⟩ hn.2 hm.2
    (site_nonneg hρ h) (site_mono hρ hf.integrable hg.integrable he)

theorem mass_one (hν : IsFreeBoundaryState betaChi F.ν)
    (hρ : 0 < F.ρ) (hf : CompactSource f) (h : 0 ≤ f) : 1 ≤ F.mass f := by
  refine ge_of_tendsto (mass_tendsto hν hρ hf) ?_
  filter_upwards [weight_eventually hρ hf,eventually_subset_box {0}] with n hn h₀
  rw [← Price.mass_zero (box n)]
  exact Price.mass_mono ⟨0,h₀ (Finset.mem_singleton_self _)⟩
    (fun _ _ => rfl) hn.2 le_rfl (site_nonneg hρ h)

theorem mean_tendsto (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ)
    (hf : CompactSource f) (h : 0 ≤ f) (hx : IsBoundedObservable X)
    (hs : DependsOn X (S : Set Site)) :
    Tendsto (fun n => Price.mean (box n) (F.site f) X) atTop (𝓝 (F.mean f X)) := by
  obtain ⟨D,hd⟩ := F.covers_compact hf.compact
  have hi : DependsOn (X * F.weight f) (↑(S ∪ D) : Set Site) := by
    intro σ τ he
    exact congrArg₂ (· * ·)
      (hs.mono (Finset.coe_subset.mpr Finset.subset_union_left) he)
      ((hd.weight_support hρ hf.integrable).mono
        (Finset.coe_subset.mpr Finset.subset_union_right) he)
  have ht := free_tendsto hν (hx.mul (covered_weight hρ hf)) hi
  have hp := zero_lt_one.trans_le (mass_one hν hρ hf h)
  refine (ht.div (mass_tendsto hν hρ hf) hp.ne').congr' ?_
  filter_upwards [weight_eventually hρ hf] with n hn
  rw [hn.1]
  rfl

theorem read_le (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ)
    (hf : CompactSource f) (hg : CompactSource g) (h : 0 ≤ g) (he : g ≤ f) (X : Observable) :
    |F.read f g X| ≤ |F.mean g X| := by
  have hp := zero_lt_one.trans_le (mass_one hν hρ hg h)
  have hl := mass_mono hν hρ hg hf h he
  change |F.read f g X| ≤ |F.read g g X|
  rw [read,read,abs_div,abs_div,abs_of_pos hp,abs_of_pos (hp.trans_le hl)]
  exact div_le_div_of_nonneg_left (abs_nonneg _) hp hl

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion
end
