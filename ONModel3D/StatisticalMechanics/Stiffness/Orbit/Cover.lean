module

public import ONModel3D.StatisticalMechanics.Stiffness.Orbit.Tame

/-! The square weights of the lower side. Sums of products of smooth tests over the bonds
converge to integrals, and the total square weight of the lower side converges,
continuity/orbit-score.md, (9). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit

open Filter MeasureTheory QFTInfra.Foundation
open PhaseDiagram (LatticeBond)
open PhaseDiagram.Infrared (Generator difference)
open Joint (Compact grad bondPoint bondWeight slope sampleNorm angle dot)
open QuantumFieldTheory.SpinField.OrderedPhase (Scale sampleConstant reflectionPositive_of_maximal)
open QuantumFieldTheory.SpinField.OrderedPhase.Wick (testMul testMul_apply)
open QuantumFieldTheory.SpinField.Critical (RealTest)
open scoped InnerProductSpace Topology

/-- A function which is approximated by constants converges. -/
theorem exists_tendsto_of_near {ι : Type*} {l : Filter ι} [NeBot l] {f : ι → ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ L, ∀ᶠ i in l, |f i - L| ≤ ε) : ∃ L, Tendsto f l (𝓝 L) := by
  refine cauchy_map_iff_exists_tendsto.mp (Metric.cauchy_iff.mpr ⟨inferInstance, fun ε hε => ?_⟩)
  obtain ⟨L, hL⟩ := h (ε / 3) (by positivity)
  refine ⟨f '' {i | |f i - L| ≤ ε / 3}, image_mem_map hL, ?_⟩
  rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
  have h1 := abs_sub_le (f i) L (f j)
  rw [abs_sub_comm L] at h1
  rw [Real.dist_eq]
  linarith [show |f i - L| ≤ ε / 3 from hi, show |f j - L| ≤ ε / 3 from hj]

theorem abs_sum_mul_le {ι : Type*} (P : Finset ι) (f g : ι → ℝ) {A B : ℝ} (hA : ∑ p ∈ P, f p ^ 2 ≤ A)
    (hB : ∑ p ∈ P, g p ^ 2 ≤ B) : |∑ p ∈ P, f p * g p| ≤ Real.sqrt (A * B) := by
  refine Real.abs_le_sqrt ((Finset.sum_mul_sq_le_sq_mul_sq P f g).trans ?_)
  exact mul_le_mul hA hB (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    ((Finset.sum_nonneg fun _ _ => sq_nonneg _).trans hA)

variable {N : ℕ+} {β K : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {T : SpinSpace N →L[ℝ] SpinSpace N} {b : RealTest}

/-- The finite set of bonds contains all bonds which read the angle or its gradient. -/
structure Covers (P : Finset LatticeBond) (r : Scale) (b : RealTest)
    (hb : HasCompactSupport (⇑b)) : Prop where
  incident : incidentBonds (angle r b hb).support ⊆ P
  gradient : ∀ p : LatticeBond, grad b p.2 (bondPoint r p.2 p.1) ≠ 0 → p ∈ P

theorem Covers.mono {P Q : Finset LatticeBond} {r : Scale} {hb : HasCompactSupport (⇑b)}
    (h : Covers P r b hb) (hPQ : P ⊆ Q) : Covers Q r b hb :=
  ⟨h.incident.trans hPQ, fun p hp => hPQ (h.gradient p hp)⟩

theorem exists_covers (r : Scale) (b : RealTest) (hb : HasCompactSupport (⇑b)) :
    ∃ P, Covers P r b hb := by
  classical
  obtain ⟨Q, hQ⟩ := Joint.exists_bonds (Joint.compact_grad hb) r
  exact ⟨incidentBonds (angle r b hb).support ∪ Q, Finset.subset_union_left, fun p hp =>
    Finset.mem_union_right _ (hQ p.1 p.2 hp)⟩

/-- The square weights of the lower side. -/
def shareSquare (r : Scale) (b : RealTest) (P : Finset LatticeBond) : ℝ :=
  ∑ p ∈ P, share p * bondWeight r (slope r b) p ^ 2

/-- Products of two smooth tests over all bonds are integrals in the limit. -/
theorem tendsto_product {u v : Fin 3 → RealTest} {P : Scale → Finset LatticeBond}
    (hP : ∀ r (p : LatticeBond), v p.2 (bondPoint r p.2 p.1) ≠ 0 → p ∈ P r) :
    Tendsto (fun r => ∑ p ∈ P r, bondWeight r u p * bondWeight r v p) atTop (𝓝 (dot u v)) := by
  classical
  have h := tendsto_finsetSum Finset.univ fun i (_ : i ∈ Finset.univ) =>
    Joint.tendsto_bond_sum i (testMul (u i) (v i))
  simp only [testMul_apply] at h
  refine h.congr fun r => ?_
  let F (p : LatticeBond) : ℝ := (r.val⁻¹) ^ 3 * (u p.2 (bondPoint r p.2 p.1) * v p.2 (bondPoint r p.2 p.1))
  have h1 (p : LatticeBond) : bondWeight r u p * bondWeight r v p = F p := by
    rw [bondWeight_eq, bondWeight_eq]
    linear_combination u p.2 (bondPoint r p.2 p.1) * v p.2 (bondPoint r p.2 p.1) * tick_sq r
  have h2 (p : LatticeBond) (hp : p ∉ P r) : F p = 0 := by
    have h3 : v p.2 (bondPoint r p.2 p.1) = 0 := by
      by_contra hn
      exact hp (hP r p hn)
    simp only [F, h3, mul_zero]
  have h4 (i : Fin 3) : ∑' x : Site, F (x, i) = ∑ x ∈ (P r).image Prod.fst, F (x, i) :=
    tsum_eq_sum fun x hx => h2 _ fun hn => hx (Finset.mem_image_of_mem Prod.fst hn)
  change ∑ i, ∑' x : Site, F (x, i) = _
  simp only [h1, h4]
  rw [← Finset.sum_product_right']
  refine (Finset.sum_subset (fun p hp => Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp,
    Finset.mem_univ _⟩) fun p _ hp => h2 p hp).symm

/-- The total square weight of the lower side converges. -/
theorem exists_shareSquare (hb : HasCompactSupport (⇑b)) {P : Scale → Finset LatticeBond}
    (hP : ∀ r, Covers (P r) r b hb) :
    ∃ S, Tendsto (fun r => shareSquare r b (P r)) atTop (𝓝 S) := by
  obtain ⟨K, hK, hKt⟩ := eventually_tame b
  have hg := Joint.compact_grad hb
  refine exists_tendsto_of_near fun ε hε => ?_
  let δ := (ε / 3) ^ 2 / K
  have hδ : 0 < δ := by positivity
  have hpos : ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < η := self_mem_nhdsWithin
  obtain ⟨η, hη, hn⟩ := (hpos.and (halfWeight_near hb hδ)).exists
  let u := cutField (below η) (grad b)
  have hu (r : Scale) (p : LatticeBond) : bondWeight r u p =
      below η (bondPoint r p.2 p.1 0) * bondWeight r (grad b) p := by
    change tick r * cut (below η) (grad b p.2) (bondPoint r p.2 p.1) = _ * (tick r * _)
    rw [cut_apply (contDiff_below η) (hg p.2)]
    ring
  have h2 : Tendsto (fun r => 17 * sampleConstant * ∑ i, sampleNorm ((slope r b - grad b) i) ^ 2)
      atTop (𝓝 0) := by
    have h := (tendsto_finsetSum Finset.univ fun i (_ : i ∈ Finset.univ) =>
      (Joint.tendsto_slope_norm b i).pow 2).const_mul (17 * sampleConstant)
    simp only [zero_pow two_ne_zero, Finset.sum_const_zero, mul_zero] at h
    exact h
  have h3 := tendsto_product (u := u) (v := grad b) fun r p => (hP r).gradient p
  have h3' := tendsto_product (u := grad b) (v := grad b) fun r p => (hP r).gradient p
  refine ⟨dot u (grad b), ?_⟩
  let G := dot (grad b) (grad b) + 1
  have hG : 0 < G := by linarith [Joint.dot_self_nonneg (grad b)]
  filter_upwards [hKt K le_rfl, hn, eventually_ge_atTop (⟨1, one_pos⟩ : Scale),
    h2.eventually (eventually_le_nhds (show 0 < (ε / 6) ^ 2 / (K + G) by positivity)),
    (Metric.tendsto_nhds.mp h3) (ε / 3) (by positivity),
    h3'.eventually (eventually_le_nhds (lt_add_one _))] with r h4 h5 h6 h7 h8 h9
  have e1 := abs_sum_mul_le (P r) _ _ (h5 (P r)) (h4.square (P r))
  have e2 := (sum_sq_weight_le h6 (slope r b - grad b) (P r)).trans h7
  have e3 : ∑ p ∈ P r, bondWeight r u p ^ 2 ≤ G := by
    refine (Finset.sum_le_sum fun p _ => ?_).trans h9
    rw [hu, mul_pow, ← sq]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (below_nonneg _ _) (below_le_one _ _))
  have e4 := abs_sum_mul_le (P r) _ _ e3 e2
  have e5 : shareSquare r b (P r) - ∑ p ∈ P r, bondWeight r u p * bondWeight r (grad b) p =
      ∑ p ∈ P r, (halfWeight r b p - bondWeight r u p) * bondWeight r (slope r b) p +
        ∑ p ∈ P r, bondWeight r u p * bondWeight r (slope r b - grad b) p := by
    rw [shareSquare, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [halfWeight, bondWeight_sub]
    ring
  have e6 : Real.sqrt (δ * K) = ε / 3 := by
    rw [show δ * K = (ε / 3) ^ 2 from div_mul_cancel₀ _ hK.ne', Real.sqrt_sq (by positivity)]
  have e7 : Real.sqrt (G * ((ε / 6) ^ 2 / (K + G))) ≤ ε / 6 := by
    refine (Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq (by positivity : 0 ≤ ε / 6))
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [mul_pos (sq_pos_of_pos (show 0 < ε / 6 by positivity)) hK]
  rw [e6] at e1
  rw [Real.dist_eq] at h8
  have e8 := abs_add_le (shareSquare r b (P r) - ∑ p ∈ P r, bondWeight r u p * bondWeight r (grad b) p)
    ((∑ p ∈ P r, bondWeight r u p * bondWeight r (grad b) p) - dot u (grad b))
  rw [sub_add_sub_cancel] at e8
  have e9 := abs_add_le (∑ p ∈ P r, (halfWeight r b p - bondWeight r u p) * bondWeight r (slope r b) p)
    (∑ p ∈ P r, bondWeight r u p * bondWeight r (slope r b - grad b) p)
  rw [← e5] at e9
  linarith [e4.trans e7]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit
end
