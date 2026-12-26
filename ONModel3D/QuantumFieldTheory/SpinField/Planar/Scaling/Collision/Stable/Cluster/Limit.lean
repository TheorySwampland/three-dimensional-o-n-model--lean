module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Stable.Cluster.Data
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Stable.Separate.Bound

/-! An ultrafilter selects a limit of all entries of the table at once.
The bound on each pair may depend on both labels. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Stable

open Filter
open scoped Topology

variable {I : Type} {ι : Type*} {A : ι → Data I}

/-- The independent pair bounds give an eventual norm bound for each word. -/
theorem bound_of_pairs {L : Filter ι} (ha : ∀ᶠ i in L, Result (A i))
    (hb : ∀ x y, ∃ C : ℝ, ∀ᶠ i in L, (A i [x] [y]).re ≤ C) (p n : List I) :
    ∃ C : ℝ, ∀ᶠ i in L, ‖A i p n‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := bound_on_words hb p n
  refine ⟨(p.length.factorial : ℝ) * C ^ p.length,?_⟩
  filter_upwards [ha,h] with i hi hi' using hi.bound p n hC hi'

theorem cluster (L : Ultrafilter ι) (ha : ∀ᶠ i in (L : Filter ι), Result (A i))
    (hb : ∀ x y, ∃ C : ℝ, ∀ᶠ i in (L : Filter ι), (A i [x] [y]).re ≤ C) :
    ∃ F : Data I, Result F ∧ ∀ p n, Tendsto (fun i => A i p n) L (𝓝 (F p n)) := by
  obtain ⟨F,hF⟩ := cluster_data L (A := A) (bound_of_pairs ha hb)
  exact ⟨F,Result.of_tendsto ha hF,hF⟩

/-- Entries can be changed off a large set that depends on the word. -/
theorem cluster_congr (L : Ultrafilter ι) {B : ι → Data I}
    (ha : ∀ᶠ i in (L : Filter ι), Result (A i))
    (he : ∀ p n, (fun i => A i p n) =ᶠ[(L : Filter ι)] (fun i => B i p n))
    (hb : ∀ x y, ∃ C : ℝ, ∀ᶠ i in (L : Filter ι), (B i [x] [y]).re ≤ C) :
    ∃ F : Data I, Result F ∧ ∀ p n, Tendsto (fun i => B i p n) L (𝓝 (F p n)) := by
  have h (x y : I) : ∃ C : ℝ, ∀ᶠ i in (L : Filter ι), (A i [x] [y]).re ≤ C := by
    obtain ⟨C,hC⟩ := hb x y
    refine ⟨C,?_⟩
    filter_upwards [hC,he [x] [y]] with i hi hi' using (congrArg Complex.re hi').le.trans hi
  obtain ⟨F,hF,ht⟩ := cluster L ha h
  exact ⟨F,hF,fun p n => (ht p n).congr' (he p n)⟩

/-- A pointwise pair limit is retained in the full table. -/
theorem cluster_pair (L : Ultrafilter ι) (ha : ∀ᶠ i in (L : Filter ι), Result (A i))
    {K : I → I → ℝ} (hk : ∀ x y, Tendsto (fun i => (A i [x] [y]).re) L (𝓝 (K x y))) :
    ∃ F : Data I, Result F ∧ (∀ x y, F [x] [y] = (K x y : ℂ)) ∧
      ∀ p n, Tendsto (fun i => A i p n) L (𝓝 (F p n)) := by
  obtain ⟨F,hF,ht⟩ := cluster L ha fun x y => ⟨K x y + 1,
    (hk x y).eventually_le_const (lt_add_one _)⟩
  refine ⟨F,hF,fun x y => ?_,ht⟩
  exact (hF.symmetric.real _ _).trans (congrArg Complex.ofReal
    (tendsto_nhds_unique ((Complex.continuous_re.tendsto _).comp (ht [x] [y])) (hk x y)))

/-- For a nontrivial filter one can pass to a refining ultrafilter. -/
theorem cluster_refinement {L : Filter ι} [L.NeBot] (ha : ∀ᶠ i in L, Result (A i))
    (hb : ∀ x y, ∃ C : ℝ, ∀ᶠ i in L, (A i [x] [y]).re ≤ C) :
    ∃ U : Ultrafilter ι, (U : Filter ι) ≤ L ∧
      ∃ F : Data I, Result F ∧ ∀ p n, Tendsto (fun i => A i p n) U (𝓝 (F p n)) := by
  refine ⟨Ultrafilter.of L,Ultrafilter.of_le L,cluster _ (ha.filter_mono (Ultrafilter.of_le L)) ?_⟩
  intro x y
  obtain ⟨C,hC⟩ := hb x y
  exact ⟨C,hC.filter_mono (Ultrafilter.of_le L)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Stable
