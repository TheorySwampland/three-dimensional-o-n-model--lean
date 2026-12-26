module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Stable.Cluster.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Stable.Separate

/-! A limit of weighted magnetic moments with independently moving
positive and negative windows. The index set of labels is unrestricted.
All eventual conditions are local to one label or a pair of labels. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision

open Critical Filter
open Stable (windowTable)
open scoped Topology

variable {I : Type} {ι : Type*} {ν : State} {S : LatticeFamily} {z : UnitFn}
    {μ : FieldLaw 2} {Δ : ℝ}

/-- Every mixed word converges along the same ultrafilter. The two-point
bounds are required separately for each pair and can be different. -/
theorem Input.cluster_labels (h : Input ν S z μ Δ) (L : Ultrafilter ι)
    (f g : ι → I → RealTest) (r s : ι → I → ℝ)
    (hf : ∀ x, ∀ᶠ i in (L : Filter ι), Window (f i x))
    (hg : ∀ y, ∀ᶠ i in (L : Filter ι), Window (g i y))
    (hr : ∀ x, ∀ᶠ i in (L : Filter ι), 0 ≤ r i x)
    (hs : ∀ y, ∀ᶠ i in (L : Filter ι), 0 ≤ s i y)
    (hb : ∀ x y, ∃ C : ℝ, ∀ᶠ i in (L : Filter ι), r i x * s i y * pair μ (f i x) (g i y) ≤ C) :
    ∃ F : Stable.Data I, Stable.Result F ∧
      ∀ p n, Tendsto (fun i => windowTable μ (f i) (g i) (r i) (s i) p n) L (𝓝 (F p n)) := by
  obtain ⟨f',r',hf',hr',hp⟩ := Stable.valid_side f r hf hr
  obtain ⟨g',s',hg',hs',hn⟩ := Stable.valid_side g s hg hs
  refine Stable.cluster_congr L
    (A := fun i => windowTable μ (f' i) (g' i) (r' i) (s' i))
    (Eventually.of_forall fun i =>
      h.result_labels (f' i) (g' i) (hf' i) (hg' i) (r' i) (s' i) (hr' i) (hs' i)) ?_ ?_
  · intro p n
    filter_upwards [hp p,hn n] with i hpi hni
    simp only [windowTable,Stable.scaled,hpi.1,hpi.2,hni.1,hni.2]
  · intro x y
    obtain ⟨C,hC⟩ := hb x y
    exact ⟨C,hC.mono fun i hi => by simpa only [h.windowTable_pair,Complex.ofReal_re] using hi⟩

/-- Prescribed limits of the weighted covariances identify all pairs
of the limiting table. -/
theorem Input.cluster_pair (h : Input ν S z μ Δ) (L : Ultrafilter ι)
    (f g : ι → I → RealTest) (r s : ι → I → ℝ)
    (hf : ∀ x, ∀ᶠ i in (L : Filter ι), Window (f i x))
    (hg : ∀ y, ∀ᶠ i in (L : Filter ι), Window (g i y))
    (hr : ∀ x, ∀ᶠ i in (L : Filter ι), 0 ≤ r i x)
    (hs : ∀ y, ∀ᶠ i in (L : Filter ι), 0 ≤ s i y)
    {K : I → I → ℝ} (hk : ∀ x y,
      Tendsto (fun i => r i x * s i y * pair μ (f i x) (g i y)) L (𝓝 (K x y))) :
    ∃ F : Stable.Data I, Stable.Result F ∧ (∀ x y, F [x] [y] = (K x y : ℂ)) ∧
      ∀ p n, Tendsto (fun i => windowTable μ (f i) (g i) (r i) (s i) p n) L (𝓝 (F p n)) := by
  obtain ⟨F,hF,ht⟩ := h.cluster_labels L f g r s hf hg hr hs fun x y =>
    ⟨K x y + 1,(hk x y).eventually_le_const (lt_add_one _)⟩
  refine ⟨F,hF,fun x y => tendsto_nhds_unique (ht [x] [y]) ?_,ht⟩
  simp only [h.windowTable_pair]
  exact (hk x y).ofReal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision
