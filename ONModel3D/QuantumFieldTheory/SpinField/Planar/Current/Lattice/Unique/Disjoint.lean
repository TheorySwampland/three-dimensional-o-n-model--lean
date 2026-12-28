module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Compact.Partition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Window.Join

/-!
# Products of windows with disjoint supports are dense

Cut every window of a product by a fine partition. The terms with two
touching supports carry a vanishing part of the second moment, since the
magnetic kernel is locally integrable. The products with pairwise disjoint
supports therefore span all functions of the region.
-/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Scaling.Collision (HasProducts)
open Stress Stress.Shear.Net
open Stress.Shear.Net.Window (Atom Interior raw placed reflected radial contraction total)
open Stress.Shear.Positive (Magnetic)
open Stress.Multiple.Expansion.Window (Block)
open scoped Topology RealInnerProductSpace
open Scaling.Compact (Partition)
open NonGaussian.Wick.Contact (exists_window)
open Stress.Shear.Net.Window (mass moment density)

variable {μ : FieldLaw 2} {K : Kernel 2} {U : Set (Point 2)} {n : ℕ} {r : ℝ}
    {l : Fin n → Fin 2} {f : Fin n → RealTest}


/-- The supports of the windows of a product are pairwise disjoint. -/
@[expose] def Apart (a : Block) : Prop :=
  Pairwise fun i j => Disjoint (tsupport ⇑(a.f i)) (tsupport ⇑(a.f j))

/-- The closed span of products with pairwise disjoint supports. -/
@[expose] def apartSpace (hm : HasProducts μ) (U : Set (Point 2)) : Submodule ℝ (Space μ) :=
  (Submodule.span ℝ {P | ∃ a : Block, Within U a ∧ Apart a ∧ P = raw hm a}).topologicalClosure

private theorem eval_sum (ω : Field 2) (i : Fin 2) (s : Finset Site) (c : Site → RealTest) :
    ω (componentTest (N := 2) i (∑ k ∈ s, c k)) = ∑ k ∈ s, ω (componentTest (N := 2) i (c k)) :=
  (congrArg ω (map_sum (SchwartzMap.postcompCLM ((ContinuousLinearMap.id ℝ ℝ).smulRight
    (EuclideanSpace.single i (1 : ℝ) : SpinSpace 2))) c s)).trans (map_sum ω _ s)

private theorem eval_sub (ω : Field 2) (i : Fin 2) (g k : RealTest) :
    ω (componentTest (N := 2) i (g - k)) =
      ω (componentTest (N := 2) i g) - ω (componentTest (N := 2) i k) :=
  (congrArg ω (map_sub (SchwartzMap.postcompCLM ((ContinuousLinearMap.id ℝ ℝ).smulRight
    (EuclideanSpace.single i (1 : ℝ) : SpinSpace 2))) g k)).trans (map_sub ω _ _)

/-- A selection of the cells of a partitioned product. -/
private def part (hm : HasProducts μ) (l : Fin n → Fin 2) (w : Partition f r)
    (s : Finset (Fin n → Site)) : Space μ :=
  ∑ a ∈ s, raw hm ⟨n, l, w.piece a⟩

private def weight (w : Partition f r) (s : Finset (Fin n → Site)) (x : Config 2 n) : ℝ :=
  ∑ a ∈ s, ∏ i, w.piece a i (x i)

private theorem part_all (hm : HasProducts μ) (l : Fin n → Fin 2) (w : Partition f r) :
    part hm l w w.indices = raw hm ⟨n, l, f⟩ := by
  symm
  apply Lp.ext
  have hh : ∀ᵐ ω ∂μ.toMeasure, ∀ a : Fin n → Site,
      raw hm ⟨n, l, w.piece a⟩ ω = ∏ i, ω (componentTest (l i) (w.piece a i)) :=
    ae_all_iff.mpr fun a => Law.product_ae hm (⟨n, l, w.piece a⟩ : Block).tests
  filter_upwards [Law.product_ae hm (⟨n, l, f⟩ : Block).tests, hh,
    Lp.coeFn_finsetSum w.indices (fun a => raw hm ⟨n, l, w.piece a⟩)] with ω h₁ h₂ h₃
  refine h₁.trans (Eq.trans ?_ h₃.symm)
  rw [Finset.sum_apply]
  simp only [h₂]
  change ∏ i, ω (componentTest (l i) (f i)) = _
  have he (i) : ω (componentTest (l i) (f i)) =
      ∑ k ∈ (w i).sites, ω (componentTest (l i) ((w i).cell k)) :=
    (congrArg (fun g => ω (componentTest (N := 2) (l i) g)) (w i).sum.symm).trans
      (eval_sum ω (l i) _ _)
  simp only [he]
  exact Finset.prod_univ_sum _ _

private theorem part_norm (hm : HasProducts μ) (h : RepresentsCompactMoments μ K)
    (l : Fin n → Fin 2) (w : Partition f r) (s : Finset (Fin n → Site)) :
    Integrable (fun p : Config 2 n × Config 2 n =>
      K (n + n) (Fin.append l l) (Fin.append p.1 p.2) * (weight w s p.1 * weight w s p.2)) ∧
    ‖part hm l w s‖ ^ 2 = ∫ p : Config 2 n × Config 2 n,
      K (n + n) (Fin.append l l) (Fin.append p.1 p.2) * (weight w s p.1 * weight w s p.2) := by
  have hi (a b) := moment hm h l (w.compact a) l (w.compact b)
  have he : (fun p : Config 2 n × Config 2 n =>
      K (n + n) (Fin.append l l) (Fin.append p.1 p.2) * (weight w s p.1 * weight w s p.2)) =
        fun p => ∑ a ∈ s, ∑ b ∈ s, density K l (w.piece a) l (w.piece b) p := by
    funext p
    unfold weight
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.mul_sum _ _ _
  have hint : Integrable fun p : Config 2 n × Config 2 n =>
      ∑ a ∈ s, ∑ b ∈ s, density K l (w.piece a) l (w.piece b) p :=
    integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => (hi a b).1
  rw [he]
  refine ⟨hint, ?_⟩
  rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => (hi a b).1,
    ← real_inner_self_eq_norm_sq, part, sum_inner]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ fun b _ => (hi a b).1, inner_sum]
  exact Finset.sum_congr rfl fun b _ => (hi a b).2.symm

/-- The cells with touching supports disappear in square mean. -/
private theorem retained_limit (hm : HasProducts μ) (h : RepresentsCompactMoments μ K)
    (hf : ∀ i, HasCompactSupport ⇑(f i)) {R : ℕ → ℝ} (hR : Tendsto R atTop (𝓝 0))
    (w : ∀ k, Partition f (R k)) :
    Tendsto (fun k => part hm l (w k) (w k).retained) atTop (𝓝 (raw hm ⟨n, l, f⟩)) := by
  classical
  let u (k : ℕ) (x : Config 2 n) := weight (w k) ((w k).indices \ (w k).retained) x
  have hsplit (k x) : u k x + (w k).cut x = mass f x :=
    (Finset.sum_sdiff (w k).retained_subset).trans ((w k).sum_product x)
  have hu (k x) : 0 ≤ u k x := Finset.sum_nonneg fun a _ =>
    Finset.prod_nonneg fun i _ => (w k).nonneg a i (x i)
  have hu' (k x) : u k x ≤ mass f x := by linarith only [hsplit k x, (w k).cut_nonneg x]
  have hlim : ∀ᵐ x : Config 2 n, Tendsto (fun k => u k x) atTop (𝓝 0) := by
    filter_upwards [Partition.cut_tendsto hR w] with x hx
    have := hx.const_sub (mass f x)
    rw [show mass f x - ∏ i, f i (x i) = 0 from sub_self _] at this
    exact this.congr fun k => by linarith only [hsplit k x]
  have hz : Tendsto (fun k => ‖part hm l (w k) ((w k).indices \ (w k).retained)‖ ^ 2)
      atTop (𝓝 0) := by
    simp only [fun k => (part_norm hm h l (w k) ((w k).indices \ (w k).retained)).2]
    rw [← integral_zero (Config 2 n × Config 2 n) ℝ]
    refine tendsto_integral_of_dominated_convergence (fun p => ‖density K l f l f p‖)
      (fun k => (part_norm hm h l (w k) _).1.aestronglyMeasurable)
      (moment hm h l hf l hf).1.norm (fun k => Eventually.of_forall fun p => ?_) ?_
    · change ‖_ * (u k p.1 * u k p.2)‖ ≤ ‖_ * (mass f p.1 * mass f p.2)‖
      have h₁ := (hu k p.1).trans (hu' k p.1)
      have h₂ := (hu k p.2).trans (hu' k p.2)
      rw [norm_mul _ (u k p.1 * u k p.2), norm_mul _ (mass f p.1 * mass f p.2),
        Real.norm_of_nonneg (mul_nonneg (hu k _) (hu k _)), Real.norm_of_nonneg (mul_nonneg h₁ h₂)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hu' k _) (hu' k _) (hu k _) h₁) (norm_nonneg _)
    · have h₁ := Measure.quasiMeasurePreserving_fst (μ := (volume : Measure (Config 2 n)))
        (ν := (volume : Measure (Config 2 n))) |>.ae hlim
      have h₂ := Measure.quasiMeasurePreserving_snd (μ := (volume : Measure (Config 2 n)))
        (ν := (volume : Measure (Config 2 n))) |>.ae hlim
      rw [Measure.volume_eq_prod]
      filter_upwards [h₁, h₂] with p hp hq
      simpa only [mul_zero] using (hp.mul hq).const_mul
        (K (n + n) (Fin.append l l) (Fin.append p.1 p.2))
  have hn : Tendsto (fun k => ‖part hm l (w k) ((w k).indices \ (w k).retained)‖) atTop (𝓝 0) := by
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hz.sqrt
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine hn.congr fun k => ?_
  rw [norm_sub_rev, ← part_all hm l (w k)]
  congr 1
  exact eq_sub_of_add_eq (Finset.sum_sdiff (w k).retained_subset)

private theorem nonneg_mem (hm : HasProducts μ) (h : RepresentsCompactMoments μ K)
    (hf : Within U ⟨n, l, f⟩) (hp : ∀ i x, 0 ≤ f i x) :
    raw hm ⟨n, l, f⟩ ∈ apartSpace hm U := by
  let R (k : ℕ) : ℝ := 1 / (k + 1 : ℝ)
  let w (k : ℕ) : Partition f (R k) :=
    fun i => (exists_window (hp i) (hf i).1 (show 0 < R k by unfold R; positivity)).some
  refine isClosed_closure.mem_of_tendsto (retained_limit (l := l) hm h (fun i => (hf i).1)
    (R := R) tendsto_one_div_add_atTop_nhds_zero_nat w) (Eventually.of_forall fun k => ?_)
  refine Submodule.le_topologicalClosure _ (Submodule.sum_mem _ fun a ha => ?_)
  have hi := Fintype.mem_piFinset.mp ((w k).retained_subset ha)
  refine Submodule.subset_span ⟨⟨n, l, (w k).piece a⟩, fun i => ⟨(w k).compact a i, ?_⟩,
    (w k).separated_of_mem ha, rfl⟩
  refine (closure_mono fun x hx => ?_).trans (hf i).2
  have hle := (w k i).cell_le (hi i) x
  exact fun h0 => hx (le_antisymm (hle.trans_eq h0) ((w k i).nonneg _ x))

/-- A smooth plateau between a compact set and an open set around it. -/
theorem exists_plateau {A : Set (Point 2)} (hA : IsCompact A) (hU : IsOpen U) (hAU : A ⊆ U) :
    ∃ g : RealTest, HasCompactSupport ⇑g ∧ tsupport ⇑g ⊆ U ∧ (∀ x, 0 ≤ g x) ∧ (∀ x, g x ≤ 1) ∧
      ∀ᶠ x in 𝓝ˢ A, g x = 1 := by
  obtain ⟨t, ht, hAt, htU⟩ := exists_compact_between hA hU hAU
  obtain ⟨g, hg, hg', hb⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (n := ⊤) (modelWithCornersSelf ℝ (Point 2)) hA.isClosed hAt
  have hs : tsupport ⇑g ⊆ t := closure_minimal (fun x hx => by
    by_contra hn
    exact hx (hg' x hn)) ht.isClosed
  have hc : HasCompactSupport ⇑g := ht.of_isClosed_subset (isClosed_tsupport _) hs
  exact ⟨hc.toSchwartzMap g.contMDiff.contDiff, hc, hs.trans htU, fun x => (hb x).1,
    fun x => (hb x).2, hg⟩

private theorem raw_sub (hm : HasProducts μ) (l : Fin n → Fin 2) (f : Fin n → RealTest) (i : Fin n)
    {g k : RealTest} (h : f i = g - k) :
    raw hm ⟨n, l, f⟩ = raw hm ⟨n, l, Function.update f i g⟩ -
      raw hm ⟨n, l, Function.update f i k⟩ := by
  apply Lp.ext
  filter_upwards [Law.product_ae hm (⟨n, l, f⟩ : Block).tests,
    Law.product_ae hm (⟨n, l, Function.update f i g⟩ : Block).tests,
    Law.product_ae hm (⟨n, l, Function.update f i k⟩ : Block).tests,
    Lp.coeFn_sub (raw hm ⟨n, l, Function.update f i g⟩)
      (raw hm ⟨n, l, Function.update f i k⟩)] with ω h₁ h₂ h₃ h₄
  refine h₁.trans (Eq.trans ?_ (h₄.trans (congrArg₂ (· - ·) h₂ h₃)).symm)
  change ∏ j, ω (componentTest (l j) (f j)) = ∏ j, ω (componentTest (l j) (Function.update f i g j)) -
    ∏ j, ω (componentTest (l j) (Function.update f i k j))
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun j => ω (componentTest (l j) (Function.update f i k j)))
      (Finset.mem_univ i), Function.update_self, Function.update_self, h]
  have he (q : RealTest) : ∏ j ∈ Finset.univ.erase i, ω (componentTest (l j) (Function.update f i q j)) =
      ∏ j ∈ Finset.univ.erase i, ω (componentTest (l j) (f j)) :=
    Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rw [he, he, ← sub_mul]
  exact congrArg (· * _) (eval_sub ω (l i) g k)

private theorem signed_mem (hm : HasProducts μ) (h : RepresentsCompactMoments μ K) (hU : IsOpen U)
    (s : Finset (Fin n)) : ∀ f : Fin n → RealTest, Within U ⟨n, l, f⟩ →
      (∀ i ∉ s, ∀ x, 0 ≤ f i x) → raw hm ⟨n, l, f⟩ ∈ apartSpace hm U := by
  induction s using Finset.induction_on with
  | empty => exact fun f hf hp => nonneg_mem hm h hf fun i => hp i (Finset.notMem_empty i)
  | @insert i s hi ih =>
    intro f hf hp
    obtain ⟨g, hg, hgU, hg₀, _, hg₁⟩ := exists_plateau (hf i).1.isCompact hU (hf i).2
    obtain ⟨C, hC⟩ := (hf i).1.exists_bound_of_continuous (f i).continuous
    have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC 0)
    have hle (x) : |f i x| ≤ C * g x := by
      by_cases hx : x ∈ tsupport ⇑(f i)
      · rw [hg₁.self_of_nhdsSet x hx, mul_one]
        exact hC x
      · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]
        exact mul_nonneg hC₀ (hg₀ x)
    have hCg : HasCompactSupport ⇑(C • g) := hg.comp_left (g := fun y : ℝ => C * y) (mul_zero _)
    have hsC : tsupport ⇑(C • g) ⊆ U := (tsupport_comp_subset (g := fun y : ℝ => C * y)
      (mul_zero _) ⇑g).trans hgU
    have hmem (q : RealTest) (hq : HasCompactSupport ⇑q) (hqU : tsupport ⇑q ⊆ U)
        (hq₀ : ∀ x, 0 ≤ q x) : raw hm ⟨n, l, Function.update f i q⟩ ∈ apartSpace hm U := by
      refine ih _ (fun j => ?_) fun j hj => ?_
      · by_cases hji : j = i
        · subst j
          simpa only [Function.update_self] using And.intro hq hqU
        · simpa only [Function.update_of_ne hji] using hf j
      · by_cases hji : j = i
        · subst j
          simpa only [Function.update_self] using hq₀
        · rw [Function.update_of_ne hji]
          exact hp j (by simp [hji, hj])
    rw [raw_sub hm l f i (g := C • g) (k := C • g - f i) (sub_sub_cancel _ _).symm]
    refine Submodule.sub_mem _ (hmem _ hCg hsC fun x => mul_nonneg hC₀ (hg₀ x))
      (hmem _ (hCg.sub (hf i).1) ((tsupport_sub _ _).trans (Set.union_subset hsC (hf i).2))
        fun x => sub_nonneg.mpr ((le_abs_self _).trans (hle x)))

/-- In an open region no function is lost by separating the supports. -/
theorem regionSpace_eq_apart (hm : HasProducts μ) (h : RepresentsCompactMoments μ K)
    (hU : IsOpen U) : regionSpace hm U = apartSpace hm U := by
  refine le_antisymm (Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
    isClosed_closure) (Submodule.topologicalClosure_mono (Submodule.span_mono ?_))
  · rintro P ⟨⟨n, l, f⟩, ha, rfl⟩
    exact signed_mem hm h hU Finset.univ f ha fun i hi => (hi (Finset.mem_univ i)).elim
  · rintro P ⟨a, ha, _, rfl⟩
    exact ⟨a, ha, rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique
end
