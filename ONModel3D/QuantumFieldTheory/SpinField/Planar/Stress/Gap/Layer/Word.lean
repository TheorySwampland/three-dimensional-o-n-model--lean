module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Layer.Point

/-!
# Nullity in an arbitrary finite separated word

A common small physical radius works for the finitely many slots.
Only one slot is required to have vanishing prediction. The other
predictions are bounded at that radius, with no limit assumption.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ a p u : ℝ}
    {c : Part} {n : ℕ → ℕ} {Z : Local c n} {m : ℕ} {Q : Tests}

namespace PointSource

variable {ι : Type} {V : ι → PointSource n} {b : ι → ℝ} {H : Collection ι}
    {l : Fin m → ι} {y : Config 2 m} {x : ℕ → Fin m → Site}

theorem small_radius (hy : Function.Injective y) :
    ∃ r : ℝ, 0 < r ∧ Pairwise fun i j => 10 * (r + r) < dist (y i) (y j) := by
  have he : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ i j, i ≠ j → 10 * (r + r) < dist (y i) (y j) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases he : i = j
    · exact .of_forall fun _ h => (h he).elim
    have h : Tendsto (fun r : ℝ => 10 * (r + r)) (𝓝[>] 0) (𝓝 0) := by
      have h₀ : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      simpa only [add_zero, mul_zero] using (h₀.add h₀).const_mul 10
    exact (h.eventually_lt_const (dist_pos.mpr (hy.ne he))).mono fun _ hr _ => hr
  obtain ⟨r, hr, h⟩ := ((eventually_mem_set.mpr self_mem_nhdsWithin).and he).exists
  exact ⟨r, hr, fun _ _ hij => h _ _ hij⟩

theorem reading_zero (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hd : ∀ i, (V i).Degree (b i))
    (i : Fin m) (hz : (V (l i)).Null) (hy : Function.Injective y)
    (hx : Tendsto (fun j => position (mesh (n j)) ∘ x j) atTop (𝓝 y)) :
    Tendsto (fun j => reading ν V l j (x j)) atTop (𝓝 0) := by
  obtain ⟨r, hr, hsep⟩ := small_radius hy
  obtain ⟨C, hC, hctrl⟩ := Compact.productControl hν ht
  let t := fun j => ⌊r * n j⌋₊
  have hlim := fraction_limit hn hr
  choose B hB hb using fun k => (hd (l k)).bounded_at_radius hn ht hr hlim
  let E := Finset.univ.erase i
  have he := ((hz r hr).mul_const (∏ k ∈ E, B k)).const_mul (C ^ m)
  rw [zero_mul, mul_zero] at he
  have ha := Compact.eventually_apartAt (a := mesh ∘ n) (q := fun j _ => t j)
    (r := fun _ => r) hsep hx (fun _ => hlim)
  refine Metric.tendsto_nhds.mpr fun d hd' => ?_
  filter_upwards [he.eventually_lt_const hd', ha, (fraction_grows hn hr).eventually_ge_atTop 2,
    eventually_all.mpr hb, eventually_all.mpr (fun k => (V (l k)).support_fraction hr)] with
    j hj hsep' ht' hpred hs
  have hctrl' := hctrl (fun _ => ht') hsep' (fun k => (V (l k)).bounded j)
    (fun k => dependsOn_box_mono (hs k) ((V (l k)).support j))
  rw [Real.dist_eq, sub_zero]
  refine hctrl'.trans_lt (lt_of_le_of_lt ?_ hj)
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hC.le m)
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  exact mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod₀ (fun _ _ => prediction_nonneg _ _) (fun k _ => hpred k))
    (prediction_nonneg _ _)

theorem Joint.zero_of_null (h : Joint ν V H) (hν : IsFreeBoundaryState betaChi ν)
    (ht : Current.BoundedTwist) (hn : Tendsto n atTop atTop)
    (hd : ∀ i, (V i).Degree (b i)) (i : Fin m) (hz : (V (l i)).Null)
    (hy : Function.Injective y) : H m l y = 0 := by
  have hx := Compact.representatives (mesh_vanishing.comp hn) y
  exact tendsto_nhds_unique (h.tendsto l hy hx) (reading_zero hν ht hn hd i hz hy hx)

theorem Joint.zero_of_invisible (h : Joint ν V H) (hν : IsFreeBoundaryState betaChi ν)
    (ht : Current.BoundedTwist) (hn : Tendsto n atTop atTop)
    (hd : ∀ i, (V i).Degree (b i)) (hv : LowerVacuum ν Q) (h4 : Fourth ν a) (ha : 2 < a)
    (i : Fin m) (hi : (V (l i)).Invisible ν Q) (hp : b (l i) ≤ 2)
    (hy : Function.Injective y) : H m l y = 0 :=
  h.zero_of_null hν ht hn hd i (hi.null_of_le hn (hd _) hp hv h4 ha) hy

end PointSource

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
end
