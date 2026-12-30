module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Actual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Price.Charge

/-! Cut disjoint local readings at their individual walls in the
physical tilted law. An exterior reading may be estimated in first
moment on the free graph left after all the cuts. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame

open Filter NonGaussian MeasureTheory Set StatisticalMechanics
open Stress.Fixed
open QFTInfra.Foundation (Point)
open Price (Packing Hole bundle remaining)

variable {F : Frame} {f g : Point 2 → ℝ} {H : Observable} {D S : Finset Site}
    {ι : Type} {b : ι → Hole} {s : Finset ι} {C M : ℝ}

theorem read_joint (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ)
    (hf : CompactSource f) (hg : CompactSource g) (h : 0 ≤ g) (he : g ≤ f)
    (hc : Price.Rate C) (hp : Packing D S b s)
    (hw : ∀ x ∈ D, x ∉ S → F.site g x = 0) (hh : IsBoundedObservable H)
    (hs : DependsOn H (S : Set Site))
    (hm : ∀ᶠ n in atTop, Price.mean (remaining (box n) b s) (F.site g) (fun σ => |H σ|) ≤ M) :
    |F.read f g (bundle b s H)| ≤ (∏ i ∈ s, C * (b i).charge) * M := by
  have hx : IsBoundedObservable (bundle b s H) :=
    (Price.product_bounded s _ (fun j => (b j).value_bounded)).mul hh
  have hs' : DependsOn (bundle b s H) (D : Set Site) := by
    intro σ τ e
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun i hi => ?_)
      ((hs.mono (Finset.coe_subset.mpr hp.inside)) e)
    exact ((b i).value_support.mono (Finset.coe_subset.mpr (hp.room i hi))) e
  refine (read_le hν hρ hf hg h he _).trans
    (le_of_tendsto (mean_tendsto hν hρ hg h hx hs').abs ?_)
  filter_upwards [hm,eventually_subset_box D,weight_eventually hρ hg] with n hn hd hv
  have hu : ∀ x ∉ S ∪ (box n \ D), F.site g x = 0 := by
    intro x hx
    by_cases hy : x ∈ box n
    · exact Price.extend_zero hw x hy hx
    exact hv.2 x hy
  exact (hc.field (hp.extend hd) (site_nonneg hρ h) hu hh
    (hs.mono (Finset.coe_subset.mpr Finset.subset_union_left))).trans
      (mul_le_mul_of_nonneg_left hn (hc.price_nonneg b s))

theorem read_bounded (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ)
    (hf : CompactSource f) (hg : CompactSource g) (h : 0 ≤ g) (he : g ≤ f)
    (hc : Price.Rate C) (hp : Packing D S b s)
    (hw : ∀ x ∈ D, x ∉ S → F.site g x = 0) (hh : IsBoundedObservable H)
    (hs : DependsOn H (S : Set Site)) (hm : ∀ σ, |H σ| ≤ M) :
    |F.read f g (bundle b s H)| ≤ (∏ i ∈ s, C * (b i).charge) * M :=
  read_joint hν hρ hf hg h he hc hp hw hh hs
    (.of_forall fun _ => Price.mean_abs_le _ _ hh hm)

theorem read_single (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ)
    (hf : CompactSource f) (hg : CompactSource g) (h : 0 ≤ g) (he : g ≤ f)
    (hc : Price.Rate C) (q : Hole) (hw : ∀ x ∈ q.guard, F.site g x = 0) :
    |F.read f g q.value| ≤ C * q.charge := by
  refine (read_le hν hρ hf hg h he _).trans
    (le_of_tendsto (mean_tendsto hν hρ hg h q.value_bounded q.value_support).abs ?_)
  filter_upwards [eventually_subset_box q.guard,weight_eventually hρ hg] with n hd hv
  refine hc.single_mean q hd (site_nonneg hρ h) fun x hx => ?_
  by_cases h₀ : x ∈ box n
  · exact hw x (Classical.byContradiction fun hm => hx (Finset.mem_sdiff.mpr ⟨h₀,hm⟩))
  exact hv.2 x h₀

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame
