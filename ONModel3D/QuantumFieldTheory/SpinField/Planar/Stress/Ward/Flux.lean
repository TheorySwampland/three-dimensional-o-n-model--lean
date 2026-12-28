module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Variation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Overlap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Masked
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Mask

/-! The Ward test at distinct magnetic positions reduces to the signed flux through
small deleted neighborhoods. A local bound suffices for integration against the
magnetic tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology

namespace WardFlux

open Critical.Interaction QFTInfra.CFT
open UniqueCFT (wardProduct contDiff_wardProduct)
open StressTensor.IsingIII.WardCharge (action)

variable {n : ℕ} {μ : FieldLaw 2} {K : Kernel 2} {Δ B : ℝ}
  {T : Insertion} {G : ScalarStressKernel 2 (Fin 2)}
  {f : Fin n → SpinTest 2} {v : Fin 3 → RealTest}

/-- Negative outward flux of the velocity contraction about the magnetic centers. -/
def charge (G : ScalarStressKernel 2 (Fin 2)) (l : Fin n → Fin 2)
    (v : Fin 3 → RealTest) (k : ℕ) (y : Config 2 n) : ℝ :=
  boundary G l v (fun x => collisionMask n k (Fin.cons x y)) y

/-- The masked stress density at a fixed cutoff. -/
def density (G : ScalarStressKernel 2 (Fin 2)) (f : Fin n → SpinTest 2)
    (v : Fin 3 → RealTest) (k : ℕ) (p : Point 2 × Config 2 n) : ℝ :=
  collisionMask n k (Fin.cons p.1 p.2) *
    spinTestDensity f (fun x l y =>
      G (n+1) (Fin.cons (.inr (strain v x)) (.inl ∘ l)) (Fin.cons x y)) p

/-- A test at fixed magnetic positions. The identity also holds when the mask
vanishes identically, including magnetic coincidences. -/
theorem integral_density (hg : G.IsConformal (fun _ => Δ))
    (hv : ∀ b, HasCompactSupport ⇑(v b)) (f : Fin n → SpinTest 2)
    (k : ℕ) (y : Config 2 n) :
    (∫ x, density G f v k (x,y)) =
      ∑ l : Fin n → Fin 2, charge G l v k y * wardProduct (colorTest l f) y := by
  let m := fun x : Point 2 => collisionMask n k (Fin.cons x y)
  have hsep : ∀ x ∈ tsupport m, Function.Injective (Fin.cons x y) := by
    have h : Continuous (fun x : Point 2 => (Fin.cons x y : Config 2 (n+1))) :=
      continuous_id.finCons (A := fun _ : Fin (n+1) => Point 2) continuous_const
    exact fun x hx => (collisionMask_cuts n k).2 _
      (tsupport_comp_subset_preimage (collisionMask n k) h hx)
  have h (l : Fin n → Fin 2) := integrable_masked hg l hv (collisionMask_first n k y) hsep
  simp only [density, spinTestDensity, Finset.mul_sum, ← mul_assoc]
  rw [integral_finsetSum _ fun l _ => (h l).1.mul_const _]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [integral_mul_const, (h l).2]
  rfl

/-- Control of the charge on compact configurations of separated magnetic points. -/
def HasBoundaryLimit (G : ScalarStressKernel 2 (Fin 2)) (K : Kernel 2) (Δ : ℝ) : Prop :=
  ∀ n (l : Fin n → Fin 2) (v : Fin 3 → RealTest), (∀ b, HasCompactSupport ⇑(v b)) →
    (∀ y : Config 2 n, Function.Injective y →
      Tendsto (fun k => charge G l v k y) atTop (𝓝 (action Δ v (K n l) y))) ∧
      ∀ L : Set (Config 2 n), IsCompact L → (∀ y ∈ L, Function.Injective y) →
        ∃ C : ℝ, ∀ᶠ k in atTop, ∀ y ∈ L, ‖charge G l v k y‖ ≤ C

theorem boundaryLimit_of_uniform (hs : MagneticSmooth K)
    (h : ∀ n (l : Fin n → Fin 2) (v : Fin 3 → RealTest), (∀ b, HasCompactSupport ⇑(v b)) →
      ∀ L : Set (Config 2 n), IsCompact L → (∀ y ∈ L, Function.Injective y) →
        TendstoUniformlyOn (charge G l v) (action Δ v (K n l)) atTop L) :
    HasBoundaryLimit G K Δ := by
  intro m l w hw
  constructor
  · intro y hy
    exact (h m l w hw {y} isCompact_singleton
      (by simpa only [Set.mem_singleton_iff, forall_eq] using hy)).tendsto_at (Set.mem_singleton y)
  intro L hL hi
  have hc : ContinuousOn (action Δ w (K m l)) L :=
    fun y hy => (action_continuousAt hs l Δ w (hi y hy)).continuousWithinAt
  obtain ⟨C, hC⟩ := hL.exists_bound_of_continuousOn hc
  refine ⟨C+1, ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (h m l w hw L hL hi) 1 one_pos] with k hk y hy
  rw [add_comm]
  exact (norm_le_norm_sub_add _ (action Δ w (K m l) y)).trans
    (add_le_add (by rw [← dist_eq_norm, dist_comm]; exact (hk y hy).le) (hC y hy))

private theorem tendsto_density (hg : G.IsConformal (fun _ => Δ))
    (hf : ∀ i, HasCompactSupport ⇑(f i))
    (hd : Pairwise fun i j => Disjoint (tsupport ⇑(f i)) (tsupport ⇑(f j)))
    (hv : ∀ b, HasCompactSupport ⇑(v b))
    (hi : ∀ k, Integrable (density G f v k)) (hb : HasBoundaryLimit G K Δ) :
    Tendsto (fun k => ∫ p, density G f v k p) atTop
      (𝓝 (∫ y, ∑ l : Fin n → Fin 2, action Δ v (K n l) y *
        wardProduct (colorTest l f) y)) := by
  let L := magneticSupport f
  have hL : IsCompact L := magneticSupport_compact hf
  have hinj : ∀ y ∈ L, Function.Injective y := magneticSupport_injective hd
  have hzero (l : Fin n → Fin 2) (y : Config 2 n) (hy : y ∉ L) :
      wardProduct (colorTest l f) y = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hy (color_support l f h)
  choose C hC using fun l : Fin n → Fin 2 => (hb n l v hv).2 L hL hinj
  choose A hA using fun l : Fin n → Fin 2 =>
    hL.exists_bound_of_continuousOn (contDiff_wardProduct (colorTest l f)).continuous.continuousOn
  let D := ∑ l, C l * |A l|
  have hint : Integrable (L.indicator (fun _ => D)) :=
    (integrableOn_const hL.measure_lt_top.ne).integrable_indicator hL.measurableSet
  have hi' (k : ℕ) : Integrable (density G f v k) (volume.prod volume) := hi k
  have hprod (k : ℕ) : (∫ p, density G f v k p) = ∫ y, ∫ x, density G f v k (x, y) :=
    integral_prod_symm _ (hi' k)
  simp_rw [hprod]
  refine tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall fun k =>
    (hi' k).integral_prod_right.aestronglyMeasurable) ?_ hint ?_
  · filter_upwards [eventually_all.mpr hC] with k hk
    refine Eventually.of_forall fun y => ?_
    rw [integral_density hg hv]
    by_cases hy : y ∈ L
    · rw [Set.indicator_of_mem hy]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
      rw [norm_mul]
      exact mul_le_mul (hk l y hy) ((hA l y hy).trans (le_abs_self _))
        (norm_nonneg _) ((norm_nonneg _).trans (hk l y hy))
    · simp only [Set.indicator_of_notMem hy, fun l => hzero l y hy, mul_zero,
        Finset.sum_const_zero, norm_zero, le_refl]
  · refine Eventually.of_forall fun y => ?_
    simp_rw [integral_density hg hv]
    refine tendsto_finsetSum _ fun l _ => ?_
    by_cases hy : y ∈ L
    · exact ((hb n l v hv).1 y (hinj y hy)).mul_const _
    · simp only [hzero l y hy, mul_zero]
      exact tendsto_const_nhds

/-- Only the integrated tail for strains on disjoint magnetic windows is needed
in the reduction from the boundary identity. -/
def HasStrainTail (G : ScalarStressKernel 2 (Fin 2)) (Δ B : ℝ) : Prop :=
  ∀ n (f : Fin n → SpinTest 2), (∀ i, HasCompactSupport ⇑(f i)) →
    (Pairwise fun i j => Disjoint (tsupport ⇑(f i)) (tsupport ⇑(f j))) →
    ∀ v : Fin 3 → RealTest, (∀ i, HasCompactSupport ⇑(v i)) →
      SplitTail G Δ B f (strain v) (collisionMask n)

/-- A separated charge identity and a signed small-ball estimate suffice for the
Ward identity on mutually disjoint magnetic test supports. -/
theorem separated (hm : WardMoments μ) (hk : RepresentsCompactMoments μ K)
    (hs : MagneticSmooth K) (hg : G.IsConformal (fun _ => Δ))
    (hp : HasPointSplitting G Δ B) (hb : HasSplitBound G Δ B)
    (ht : IsStressInsertion G Δ B T) (htail : HasStrainTail G Δ B)
    (hcharge : HasBoundaryLimit G K Δ) : WardSeparated μ Δ T := by
  intro m u hu hd w hw
  have ha := strain_isWindow hw
  have hlim : Tendsto (fun k => ∫ p, density G u w k p) atTop (𝓝 (T m u (strain w))) :=
    (htail m u hu hd w hw).tendsto ht hp hb hu ha (collisionMask_cuts m)
  have hi (k : ℕ) : Integrable (density G u w k) :=
    ((collisionMask_cuts m).masked_limit hp hb hu ha (ht.limit _ _ hu _ ha).1 k).2.1
  have he := tendsto_nhds_unique hlim (tendsto_density hg hu hd hw hi hcharge)
  rw [he, integral_finsetSum _ (fun l _ => (color_integral hk hs l hu hd Δ w).1)]
  exact integral_action hm hk hs hu hd Δ w

end WardFlux

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
