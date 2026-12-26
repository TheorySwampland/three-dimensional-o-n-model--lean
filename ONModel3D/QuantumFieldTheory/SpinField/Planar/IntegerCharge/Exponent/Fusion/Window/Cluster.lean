module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Window.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Window.Cauchy

/-! A positive kernel has a simultaneous coordinatewise limit along
any ultrafilter with eventual bounds on the individual diagonal entries.
Each finite quadratic form needs only finitely many of these entries. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Window

open Filter
open scoped Topology

variable {I J : Type} {ι : Type*} {d : I → ℝ} {K : I → I → ℝ}

theorem Bounded.pull (h : Bounded d K) (g : J → I) : Bounded (d ∘ g) (fun i j => K (g i) (g j)) :=
  ⟨fun T _ f c => h.pos T (g ∘ f) c, fun i j => h.symm (g i) (g j), fun i => h.bound (g i)⟩

theorem Bounded.le (h : Bounded d K) (i j : I) : |K i j| ≤ d i + d j :=
  cauchy_bound h.pos h.symm i j (h.bound i) (h.bound j)

theorem Bounded.of_limit {L : Filter ι} [L.NeBot] {A : ι → I → I → ℝ}
    (hp : ∀ᶠ k in L, Gram.PSD (A k)) (hs : ∀ᶠ k in L, ∀ i j, A k i j = A k j i)
    (hb : ∀ i, ∀ᶠ k in L, A k i i ≤ d i)
    (ht : ∀ i j, Tendsto (fun k => A k i j) L (𝓝 (K i j))) :
    Bounded d K where
  pos T _ f c := ge_of_tendsto
    (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      (ht (f i) (f j)).const_mul (c i * c j)) (hp.mono fun _ h => h T f c)
  symm i j := tendsto_nhds_unique_of_eventuallyEq (ht i j) (ht j i) (hs.mono fun _ h => h i j)
  bound i := le_of_tendsto (ht i i) (hb i)

theorem real_cluster (L : Ultrafilter ι) {x : ι → ℝ} {C : ℝ}
    (hb : ∀ᶠ k in (L : Filter ι), |x k| ≤ C) :
    Tendsto x (L : Filter ι) (𝓝 (limUnder (L : Filter ι) x)) := by
  have hm : Set.Icc (-C) C ∈ L.map x :=
    Ultrafilter.mem_map.mpr (hb.mono fun k hk => abs_le.mp hk)
  obtain ⟨y,_,hy⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hm
  rw [Ultrafilter.coe_map] at hy
  have ht : Tendsto x (L : Filter ι) (𝓝 y) := hy
  rwa [ht.limUnder_eq]

theorem Bounded.cluster (L : Ultrafilter ι) {A : ι → I → I → ℝ}
    (hp : ∀ᶠ k in (L : Filter ι), Gram.PSD (A k))
    (hs : ∀ᶠ k in (L : Filter ι), ∀ i j, A k i j = A k j i)
    (hb : ∀ i, ∀ᶠ k in (L : Filter ι), A k i i ≤ d i) :
    ∃ K, Bounded d K ∧ ∀ i j, Tendsto (fun k => A k i j) (L : Filter ι) (𝓝 (K i j)) := by
  let F (i j : I) := limUnder (L : Filter ι) (fun k => A k i j)
  have ht (i j : I) : Tendsto (fun k => A k i j) (L : Filter ι) (𝓝 (F i j)) := by
    apply real_cluster L (C := d i + d j)
    filter_upwards [hp,hs,hb i,hb j] with k hk he hi hj
    exact cauchy_bound hk he i j hi hj
  exact ⟨F,Bounded.of_limit hp hs hb ht, ht⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Window
