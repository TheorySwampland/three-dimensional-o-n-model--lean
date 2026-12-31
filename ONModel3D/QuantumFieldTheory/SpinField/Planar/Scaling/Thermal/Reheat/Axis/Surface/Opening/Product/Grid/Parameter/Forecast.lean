module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Grid.Parameter.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Grid.Parameter.Forecast

/-! One regular enlargement compares the exact exterior forecast
with the fine digit forecast for an arbitrary finite set of signals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Grid.Parameter

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Plane.Bridge (Config)
open Length (Band)
open Equator.Contact Equator.Contact.Outer Equator.Contact.Outer.Multiply
open Equator.Contact.Outer.Multiply.Grid Equator.Contact.Outer.Multiply.Grid.Parameter
open Equator.Loop.Time.Light
open UniqueCFT.Entropy
open Set
open Equator.Plane (block)
open Equator.Plane.Bridge.Bits (table)
open Entry.Reveal (seen)
open Recovery.Plane.Contact (exceptional)
open Recovery.Plane.Footprint (J)
open Recovery.Strong.Mesh (field)
open Recovery.Separation.Transfer (Square)
open scoped Topology

section Compare
open scoped RealInnerProductSpace
open Planar.Recovery.Plane.Transport (embed project_field)

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ}
    {β : ℕ → Band} {μ : FieldLaw 2} {π : ℕ → Ξ → Config} {G : Ξ → Field 2}
    {F : ℕ → Config → Field 2}

/-- Compare the two projected limits through the common coupling and
return the squared error to the original spin law. -/
theorem thermal_forecast_limit (r : Realization ρ β μ π G F)
    {D₁ D₀ : ℕ → MeasurableSpace Config} {J₁ J₀ : Set.Iic (instMeasurableSpaceField 2)}
    (h₁ : Transports ρ β μ π G D₁ J₁.val) (h₀ : Transports ρ β μ π G D₀ J₀.val)
    {b : ℕ → Config → ℝ} {X : Field 2 → ℝ}
    (hb : ∀ n, MemLp (b n) 2 (XY.freeState (β n)).toMeasure) (hX : MemLp X 2 μ.toMeasure)
    (hs : Square ρ (fun n => b n ∘ π n) (X ∘ G)) :
    Tendsto (fun n => ∫ σ, ((XY.freeState (β n)).toMeasure[b n | D₁ n] σ - (XY.freeState (β n)).toMeasure[b n | D₀ n] σ)^2 ∂(XY.freeState (β n)).toMeasure)
      atTop (𝓝 (‖(Recovery.Plane.Transport.record μ.toMeasure h₁.limit).starProjection (hX.toLp X) -
        (Recovery.Plane.Transport.record μ.toMeasure h₀.limit).starProjection (hX.toLp X)‖^2)) := by
  let P (D : ℕ → MeasurableSpace Config) (n : ℕ) := (XY.freeState (β n)).toMeasure[b n | D n] ∘ π n
  have hS₁ := h₁.project hX hb hs
  have hS₀ := h₀.project hX hb hs
  let f₁ (n : ℕ) := (hS₁.varying n).toLp (P D₁ n)
  let f₀ (n : ℕ) := (hS₀.varying n).toLp (P D₀ n)
  let x₁ := (Recovery.Plane.Transport.record μ.toMeasure h₁.limit).starProjection (hX.toLp X)
  let x₀ := (Recovery.Plane.Transport.record μ.toMeasure h₀.limit).starProjection (hX.toLp X)
  have ht₁ : Tendsto f₁ atTop (𝓝 (embed r.field x₁)) :=
    (Recovery.Plane.Transport.tendsto_iff (fun n => (hS₁.varying n).coeFn_toLp)
      (project_field r.field h₁.limit hX.coeFn_toLp)).mpr hS₁
  have ht₀ : Tendsto f₀ atTop (𝓝 (embed r.field x₀)) :=
    (Recovery.Plane.Transport.tendsto_iff (fun n => (hS₀.varying n).coeFn_toLp)
      (project_field r.field h₀.limit hX.coeFn_toLp)).mpr hS₀
  have ht := (ht₁.sub ht₀).norm.pow 2
  rw [← map_sub,(embed r.field).norm_map] at ht
  refine ht.congr fun n => ?_
  have hs₁ : ⇑(f₁ n) =ᵐ[ρ] P D₁ n := (hS₁.varying n).coeFn_toLp
  have hs₀ : ⇑(f₀ n) =ᵐ[ρ] P D₀ n := (hS₀.varying n).coeFn_toLp
  change ‖f₁ n-f₀ n‖^2 = (∫ σ, _ ∂(XY.freeState (β n)).toMeasure)
  calc
    _ = ∫ ξ, (P D₁ n ξ - P D₀ n ξ)^2 ∂ρ := by
      rw [← real_inner_self_eq_norm_sq,L2.inner_def]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub (f₁ n) (f₀ n),hs₁,hs₀] with ξ hsub hq₁ hq₀
      simp only [hsub,Pi.sub_apply,hq₁,hq₀,Real.inner_apply,sq]
    _ = _ := by
      let H (σ : Config) := ((XY.freeState (β n)).toMeasure[b n | D₁ n] σ - (XY.freeState (β n)).toMeasure[b n | D₀ n] σ)^2
      have hr₁ : Measurable ((XY.freeState (β n)).toMeasure[b n | D₁ n]) :=
        stronglyMeasurable_condExp.measurable.mono (h₁.le n) le_rfl
      have hr₀ : Measurable ((XY.freeState (β n)).toMeasure[b n | D₀ n]) :=
        stronglyMeasurable_condExp.measurable.mono (h₀.le n) le_rfl
      have hm : Measurable H := (hr₁.sub hr₀).pow_const _
      have he := integral_map (r.mesh n).aemeasurable (f := H) hm.aestronglyMeasurable
      rw [(r.mesh n).map_eq] at he
      exact he.symm

end Compare

variable {K E : Set ℂ} (g : Collar K E)
variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Config} {G : Ξ → Field 2}
    {β : ℕ → Band} {S : LatticeFamily} {z : ℕ → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2} {t : ℕ → ℝ}
    (r : Realization ρ β μ π G (fun n => field S (fun _ => z n) (a n)))
    (hS : IsRawField S) (hβ : Reheat.Realization S β a z μ)
    (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)
    (hi : Expands r) {w : ℝ} (hw : w ∈ Ioo (0:ℝ) 1)
    (hreg : ∀ i : Domain, w ∉ exceptional μ (g.region i))

include r hS hβ ht he hi hw hreg in
theorem exterior_digits :
    ∀ᶠ k in Multiply.Rows.depth, Transports ρ β μ π G
      (fun n => table (block (k n) (g.exteriorSites t w n))) (J μ (g.D w \ g.B w)) :=
  Product.Rows.transport_digits r (record_transport g r hS hβ ht he hi hw hreg (.inl 4))

include r hS hβ ht he hi hw hreg in
/-- The enlarged window can be chosen arbitrarily near the regular
parameter. Its predicted signals share one final volume threshold. -/
theorem exterior_forecast {k : ℕ → ℕ}
    (hk : Transports ρ β μ π G (fun n => table (block (k n) (g.exteriorSites t w n)))
      (J μ (g.D w \ g.B w)))
    {ι : Type*} [Fintype ι] {b : ι → ℕ → Config → ℝ} {X : ι → Field 2 → ℝ}
    (hb : ∀ j n, MemLp (b j n) 2 (XY.freeState (β n)).toMeasure) (hX : ∀ j, MemLp (X j) 2 μ.toMeasure)
    (hs : ∀ j, Square ρ (fun n => b j n ∘ π n) (X j ∘ G))
    {v ε : ℝ} (hv : w < v) (hε : 0 < ε) :
    ∃ u ∈ Ioo w v, u ∈ Ioo (0:ℝ) 1 ∧ u ∉ g.aligned gridAxes ∧
      (∀ i : Domain, u ∉ exceptional μ (g.region i)) ∧
      ∀ᶠ n in atTop, ∀ j, (∫ σ,
        ((XY.freeState (β n)).toMeasure[b j n | seen ↑(g.exteriorSites t u n)] σ -
          (XY.freeState (β n)).toMeasure[b j n | table (block (k n) (g.exteriorSites t w n))] σ)^2 ∂(XY.freeState (β n)).toMeasure) ≤ ε := by
  let P (u : ℝ) (j : ι) := (Recovery.Plane.Contact.window μ (fun q => g.D q \ g.B q) u).starProjection ((hX j).toLp (X j))
  have hnear : ∀ᶠ u in 𝓝 w, ∀ j, ‖P u j-P w j‖^2 < ε := by
    apply eventually_all.mpr
    intro j
    have h := g.exterior_projection_continuous μ hreg ((hX j).toLp (X j))
    have ht' : Tendsto (fun u => ‖P u j-P w j‖^2) (𝓝 w) (𝓝 0) := by
      simpa only [sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0)] using
        ((show Tendsto (fun u => P u j) (𝓝 w) (𝓝 (P w j)) from h).sub (tendsto_const_nhds (x := P w j))).norm.pow 2
    exact ht'.eventually_lt_const hε
  obtain ⟨δ,hδ,hδ'⟩ := Metric.eventually_nhds_iff.mp hnear
  obtain ⟨u,hu,hu₀,haxes,hu_reg⟩ := g.exists_after_avoiding μ gridAxes_countable hw
    (lt_min hv (lt_add_of_pos_right w hδ))
  refine ⟨u,⟨hu.1,hu.2.trans_le (min_le_left _ _)⟩,hu₀,haxes,hu_reg,?_⟩
  have hdist : dist u w < δ := by
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hu.1.le)]
    exact sub_lt_iff_lt_add.mpr (by simpa only [add_comm] using hu.2.trans_le (min_le_right _ _))
  have huTr := record_transport g r hS hβ ht he hi hu₀ hu_reg (.inl 4)
  apply eventually_all.mpr
  intro j
  have hlim := thermal_forecast_limit r (J₁ := ⟨_,huTr.limit⟩) (J₀ := ⟨_,hk.limit⟩) huTr hk (hb j) (hX j) (hs j)
  exact (hlim.eventually_lt_const (hδ' hdist j)).mono fun _ hh => hh.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Grid.Parameter
end
