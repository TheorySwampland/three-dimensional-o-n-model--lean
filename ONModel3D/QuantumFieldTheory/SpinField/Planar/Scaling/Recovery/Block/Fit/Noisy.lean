module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Fit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Unit.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Placement.Ring
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Placement.Border
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Compression.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Distance.Test

/-! A single compactly supported noisy panel gives the prediction for
all bounded remote tests, both inside a moving rectangular boundary
and on its full exterior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Fit

open Critical NonGaussian Filter QFTInfra.Foundation MeasureTheory
open Stress.Fixed.Gap.Report (Test)
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)
open Scaling.Equator.Window
open scoped Topology

variable {ν : Ramp.Channel.State} {a : ℕ → Spacing} {e : ℕ → Site × Site}
    {u v : Point 2} {D : Set (Point 2)} {δ : ℝ} {B : ℕ → Set Site}

private theorem bounded {i : ℕ} {F : SpinConfiguration 2 → ℝ}
    (hf : Distance.Tests B i F) : Test F 1 :=
  ⟨hf.1,fun x => (abs_of_nonneg (hf.2.1 x).1).trans_le (hf.2.1 x).2⟩

theorem noisy_inner (hν : IsFreeBoundaryState betaChi ν)
    (ha : Vanishing a) (hw : ∀ j, u j < v j)
    (hu : Tendsto (fun i => location (a i) (e i).1) atTop (𝓝 u))
    (hv : Tendsto (fun i => location (a i) (e i).2) atTop (𝓝 v))
    (hδ : 0 < δ) (hD : Placement.thin u v δ ⊆ D)
    (hg : ∀ᶠ i in atTop, ∀ x ∈ (rect (e i) : Set Site), ∀ y ∈ B i,
      δ ≤ (a i).val * ‖x-y‖) :
    Compression.Noisy ν D a (fun i => (rect (e i) : Set Site)) (Distance.Tests B) := by
  obtain ⟨M,n,hn,hs⟩ := scale ha hw hu hv hδ
  have hM : ∀ᶠ i in atTop, Layer.radius (a i) ≤ M * n i := hs.mono fun _ hi => hi.2.1
  have hl : ∀ᶠ i in atTop, 16*(a i).val*n i ≤ δ := by
    filter_upwards [hs] with i hi
    exact hi.2.2.2.2.2.2.2
  intro d hd
  obtain ⟨m,H,hm,hH,hf⟩ := choose hν M (show 0 < d^4/8 by positivity)
  obtain ⟨U,hU,hV,hv'⟩ := Placement.inner_ring ha hu hv hn hM hm hδ hl
  refine ⟨U,H,hU,hV.trans hD,hH,?_⟩
  filter_upwards [hs,hg,hn.eventually hf,hv'] with i hi hgi hi' hv''
  obtain ⟨hp,hr,_,he,hk,_,_,hl'⟩ := hi
  obtain ⟨Y,hy,hc⟩ := (hi' _ _ hr he (hk _ (Nat.div_le_self _ m))).1
  refine ⟨Y,(Finset.coe_subset.mpr hy.1).trans hv'',hy.2,?_⟩
  intro F hF
  have hA := hy.1.trans (Finset.sdiff_subset.trans (erode_subset (e i) _))
  exact Exterior.far hν hA (subset_inflate _ _) rfl hd hc (bounded hF)
    (hF.2.2.mono (Unit.inner he hp hl' hgi))

theorem noisy_outer (hν : IsFreeBoundaryState betaChi ν)
    (ha : Vanishing a) (hw : ∀ j, u j < v j)
    (hu : Tendsto (fun i => location (a i) (e i).1) atTop (𝓝 u))
    (hv : Tendsto (fun i => location (a i) (e i).2) atTop (𝓝 v))
    (hδ : 0 < δ) (hD : Placement.border u v δ ⊆ D)
    (hg : ∀ᶠ i in atTop, ∀ x ∈ (rect (e i) : Set Site)ᶜ, ∀ y ∈ B i,
      δ ≤ (a i).val * ‖x-y‖) :
    Compression.Noisy ν D a (fun i => (rect (e i) : Set Site)ᶜ) (Distance.Tests B) := by
  obtain ⟨M,n,hn,hs⟩ := scale ha hw hu hv hδ
  have hM : ∀ᶠ i in atTop, Layer.radius (a i) ≤ M * n i := hs.mono fun _ hi => hi.2.1
  have hl : ∀ᶠ i in atTop, 16*(a i).val*n i ≤ δ := by
    filter_upwards [hs] with i hi
    exact hi.2.2.2.2.2.2.2
  intro d hd
  obtain ⟨m,H,hm,hH,hf⟩ := choose hν M (show 0 < d^4/8 by positivity)
  obtain ⟨U,hU,hV,hv'⟩ := Placement.outer_ring ha hu hv hn hM
    (hs.mono fun _ hi => hi.2.2.1) hm hδ hl
  refine ⟨U,H,hU,hV.trans hD,hH,?_⟩
  filter_upwards [hs,hg,hn.eventually hf,hv'] with i hi hgi hi' hv''
  obtain ⟨hp,hr,_,he,hk,_,_,hl'⟩ := hi
  obtain ⟨Y,hy,hc⟩ := (hi' _ _ hr he (hk _ (Nat.div_le_self _ m))).2
  refine ⟨Y,(Finset.coe_subset.mpr hy.1).trans hv'',hy.2,?_⟩
  intro F hF
  have hA := hy.1.trans (outer_room (e i) (Nat.div_le_self _ m))
  have hB := erode_subset (e i) (12*n i)
  exact Exterior.near hν hA (margin _ hp)
    (Finset.disjoint_left.mpr fun _ hx hy => (Finset.mem_sdiff.mp hx).2 hy)
    hB hd hc (bounded hF) (hF.2.2.mono (Unit.outer he hp hl' hgi))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Fit
end
