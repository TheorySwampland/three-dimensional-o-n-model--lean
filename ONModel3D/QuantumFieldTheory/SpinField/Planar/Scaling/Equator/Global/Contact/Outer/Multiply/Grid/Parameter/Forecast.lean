module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Grid.Parameter.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Grid.Parameter.Forecast.Compare

/-! One regular enlargement compares the exact exterior forecast
with the fine digit forecast for an arbitrary finite set of signals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Grid.Parameter

open Critical Filter MeasureTheory Set StatisticalMechanics
open Equator.Plane (block)
open Equator.Plane.Bridge (Config)
open Equator.Plane.Bridge.Bits (table)
open Entry.Reveal (seen)
open NonGaussian (betaChi)
open Recovery.Plane (Realization Transports)
open Recovery.Plane.Contact (exceptional)
open Recovery.Plane.Contact.Interior (Expands)
open Recovery.Plane.Footprint (J)
open Recovery.Separation.Transfer (Square)
open Recovery.Strong.Mesh (field)
open scoped Topology

def gridAxes : Set ℝ :=
  range fun p : ℕ × ℤ => Recovery.Plane.Local.width p.1 * (p.2:ℝ)

theorem gridAxes_countable : gridAxes.Countable := countable_range _

variable {K E : Set ℂ} (g : Collar K E)

def Collar.exteriorSites (t : ℕ → ℝ) (w : ℝ) : Rows.Sites :=
  sites t alignedPose (g.D w \ g.B w)

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Config} {G : Ξ → Field 2}
    {ν : ProbabilityMeasure Config} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2} {t : ℕ → ℝ}
    (r : Realization ρ ν.toMeasure μ π G (fun n => field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)
    (hi : Expands r) {w : ℝ} (hw : w ∈ Ioo (0:ℝ) 1)
    (hreg : ∀ i : Domain, w ∉ exceptional μ (g.region i))

include r hν hS ha hl hn ht he hi hw hreg in
theorem Collar.exterior_digits :
    ∀ᶠ k in Rows.depth, Transports ρ ν.toMeasure μ π G
      (fun n => table (block (k n) (g.exteriorSites t w n))) (J μ (g.D w \ g.B w)) :=
  Rows.transport_digits r (g.transports r hν hS ha hl hn ht he hi hw hreg (.inl 4))

include r hν hS ha hl hn ht he hi hw hreg in
/-- The enlarged window can be chosen arbitrarily near the regular
parameter. Its predicted signals share one final volume threshold. -/
theorem Collar.exterior_forecast {k : ℕ → ℕ}
    (hk : Transports ρ ν.toMeasure μ π G (fun n => table (block (k n) (g.exteriorSites t w n)))
      (J μ (g.D w \ g.B w)))
    {ι : Type*} [Fintype ι] {b : ι → ℕ → Config → ℝ} {X : ι → Field 2 → ℝ}
    (hb : ∀ j n, MemLp (b j n) 2 ν.toMeasure) (hX : ∀ j, MemLp (X j) 2 μ.toMeasure)
    (hs : ∀ j, Square ρ (fun n => b j n ∘ π n) (X j ∘ G))
    {v ε : ℝ} (hv : w < v) (hε : 0 < ε) :
    ∃ u ∈ Ioo w v, u ∈ Ioo (0:ℝ) 1 ∧ u ∉ g.aligned gridAxes ∧
      (∀ i : Domain, u ∉ exceptional μ (g.region i)) ∧
      ∀ᶠ n in atTop, ∀ j, (∫ σ,
        (ν.toMeasure[b j n | seen ↑(g.exteriorSites t u n)] σ -
          ν.toMeasure[b j n | table (block (k n) (g.exteriorSites t w n))] σ)^2 ∂ν.toMeasure) ≤ ε := by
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
  have huTr := g.transports r hν hS ha hl hn ht he hi hu₀ hu_reg (.inl 4)
  apply eventually_all.mpr
  intro j
  have hlim := forecast_limit r (J₁ := ⟨_,huTr.limit⟩) (J₀ := ⟨_,hk.limit⟩) huTr hk (hb j) (hX j) (hs j)
  exact (hlim.eventually_lt_const (hδ' hdist j)).mono fun _ hh => hh.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Grid.Parameter
end
