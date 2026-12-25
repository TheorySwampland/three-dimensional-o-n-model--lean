module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source.Block
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source.Definition
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Chain.Positive
public import ONModel3D.StatisticalMechanics.Stiffness.Slab.Relabel
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.Passage

/-! Positive correlation of the two blocks and of the amplitudes in a boundary
state after positive one-site tilts, discovery/front.md and positive/active.md.
The finite tori give it for the bonds of the blocks, and nonnegative weights
add them up. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source

open MeasureTheory Filter
open QuantumFieldTheory.SpinField.OrderedPhase.Radial
open QuantumFieldTheory.SpinField.Critical (weightedSpin weightedSpin_apply)
open scoped Topology InnerProductSpace

section Linear

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [OpensMeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {w F G : Ω → ℝ}

omit [TopologicalSpace Ω] [CompactSpace Ω] [OpensMeasurableSpace Ω] [IsFiniteMeasure μ] in
theorem positive_symm (h : Positive μ w F G) : Positive μ w G F := by
  unfold Positive at h ⊢
  rw [mul_comm]
  simpa only [mul_comm (G _)] using h

theorem positive_sum (hw : Continuous w) (hG : Continuous G) {ι : Type*} (A : Finset ι)
    {a : ι → ℝ} {F : ι → Ω → ℝ} (ha : ∀ k ∈ A, 0 ≤ a k) (hF : ∀ k, Continuous (F k))
    (h : ∀ k ∈ A, Positive μ w (F k) G) : Positive μ w (fun ω => ∑ k ∈ A, a k * F k ω) G := by
  have hi {H : Ω → ℝ} (hH : Continuous H) : Integrable H μ :=
    hH.integrable_of_hasCompactSupport (.of_compactSpace _)
  have h1 : (∫ ω, w ω * ∑ k ∈ A, a k * F k ω ∂μ) = ∑ k ∈ A, a k * ∫ ω, w ω * F k ω ∂μ := by
    simp only [Finset.mul_sum, mul_left_comm (w _)]
    exact (integral_finsetSum _ fun k _ => (hi (hw.mul (hF k))).const_mul (a k)).trans
      (Finset.sum_congr rfl fun k _ => integral_const_mul _ _)
  have h2 : (∫ ω, w ω * ((∑ k ∈ A, a k * F k ω) * G ω) ∂μ) =
      ∑ k ∈ A, a k * ∫ ω, w ω * (F k ω * G ω) ∂μ := by
    simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc, mul_left_comm (w _) (a _)]
    exact (integral_finsetSum _ fun k _ => (hi (hw.mul ((hF k).mul hG))).const_mul (a k)).trans
      (Finset.sum_congr rfl fun k _ => integral_const_mul _ _)
  unfold Positive
  rw [h1, h2, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  rw [mul_assoc, mul_left_comm (∫ _, _ ∂μ)]
  exact mul_le_mul_of_nonneg_left (h k hk) (ha k hk)

theorem positive_add_const (hw : Continuous w) (hF : Continuous F) (hG : Continuous G) (c : ℝ)
    (h : Positive μ w F G) : Positive μ w (fun ω => F ω + c) G := by
  have hi {H : Ω → ℝ} (hH : Continuous H) : Integrable H μ :=
    hH.integrable_of_hasCompactSupport (.of_compactSpace _)
  have h1 : (∫ ω, w ω * (F ω + c) ∂μ) = (∫ ω, w ω * F ω ∂μ) + c * ∫ ω, w ω ∂μ := by
    simp only [mul_add, mul_comm _ c]
    rw [← integral_const_mul]
    exact integral_add (hi (hw.mul hF)) ((hi hw).const_mul c)
  have h2 : (∫ ω, w ω * ((F ω + c) * G ω) ∂μ) =
      (∫ ω, w ω * (F ω * G ω) ∂μ) + c * ∫ ω, w ω * G ω ∂μ := by
    simp only [add_mul, mul_add, mul_left_comm _ c]
    rw [← integral_const_mul]
    exact integral_add (hi (hw.mul (hF.mul hG))) ((hi (hw.mul hG)).const_mul c)
  unfold Positive at h ⊢
  rw [h1, h2]
  linarith

end Linear

variable {N : ℕ+} {β : ℝ} {i j k : Fin N} {A : Finset (Fin N)}

/-- The torus law is a graph density without fields. -/
theorem torus_density {V : Type} [AddCommGroup V] [Fintype V] (D : Split A i k) (π : Site →+ V)
    (hβ : 0 ≤ β) : ∃ c, Density D (torusGraph π hβ le_rfl le_rfl) (torusLaw N β π).toMeasure 1 c := by
  refine ⟨(torusPartition N β π)⁻¹, inv_pos.mpr (torusPartition_pos _ _ _), fun H _ => ?_⟩
  rw [integral_torusLaw, ← div_eq_inv_mul]
  refine congrArg (· / _) (integral_congr_ae (.of_forall fun η => ?_))
  simp only [torusGraph_boltzmann, zero_mul, add_zero, Real.exp_zero, mul_one, Pi.one_apply, one_mul]

variable {ν : ProbabilityMeasure (SpinConfiguration N)}

theorem continuous_block (B : Finset (Fin N)) (x y : Site) :
    Continuous fun σ : SpinConfiguration N => proj B (σ x) (σ y) := by
  have h : Continuous fun σ : SpinConfiguration N => (σ x, σ y) :=
    (continuous_apply x).prodMk (continuous_apply y)
  exact (continuous_proj B).comp h

/-- The four correlations for the bonds of the blocks of a boundary state. -/
theorem state_blocks (h : Threshold.BoundaryState β ν) (D : Split A i k) {J : Type} [Fintype J]
    (v : J → Site) {w : J → ℝ → ℝ} (hw : ∀ a, Continuous (w a))
    (hp : ∀ a, ∀ t ∈ Set.Icc (0:ℝ) 1, 0 < w a t) (x y x' y' : Site) :
    let W : SpinConfiguration N → ℝ := fun σ => ∏ a, w a (proj A (σ (v a)) (σ (v a)))
    Positive ν.toMeasure W (fun σ => proj A (σ x) (σ y)) (fun σ => -proj Aᶜ (σ x') (σ y')) ∧
      Positive ν.toMeasure W (fun σ => proj A (σ x) (σ y)) (fun σ => proj A (σ x') (σ x')) ∧
      Positive ν.toMeasure W (fun σ => -proj Aᶜ (σ x) (σ y)) (fun σ => proj A (σ x') (σ x')) := by
  intro W
  have hW : Continuous W := continuous_finsetProd _ fun a _ => (hw a).comp (continuous_block A _ _)
  have hl {F G : SpinConfiguration N → ℝ} (hF : Continuous F) (hG : Continuous G)
      (ht : ∀ n, Positive (torusLaw N β (dyadicProjection n)).toMeasure
        (W ∘ extendPeriod (dyadicProjection n)) (F ∘ extendPeriod (dyadicProjection n))
          (G ∘ extendPeriod (dyadicProjection n))) : Positive ν.toMeasure W F G :=
    Positive.of_tendsto (Growth.Chain.torus_limit h) hW hF hG (.of_forall fun n =>
      (positive_map_iff _ (continuous_extendPeriod N _) hW hF hG).mpr (ht n))
  have hA := continuous_block (N := N) A
  have hB (x y : Site) := (continuous_block (N := N) Aᶜ x y).neg
  refine ⟨hl (hA x y) (hB x' y') fun n => ?_, hl (hA x y) (hA x' x') fun n => ?_,
    hl (hB x y) (hA x' x') fun n => ?_⟩ <;>
  obtain ⟨c, hd⟩ := torus_density (N := N) D (dyadicProjection n) h.pos.le
  · exact tilted_blocks hd (fun a => dyadicProjection n (v a)) hw hp _ _ _ _
  · have := tilted_amplitude hd (fun a => dyadicProjection n (v a)) hw hp
      (continuous_left (dyadicProjection n x) (dyadicProjection n y)) (monotone_left _ _ _ _ _)
      (dyadicProjection n x')
    simp only [left, Function.comp_apply, D.left] at this
    exact this
  · have := tilted_amplitude hd (fun a => dyadicProjection n (v a)) hw hp
      (continuous_right (dyadicProjection n x) (dyadicProjection n y)).neg
      (monotone_right _ _ _ _ _) (dyadicProjection n x')
    simp only [right, Pi.neg_apply, Function.comp_apply, D.right] at this
    exact this

theorem plane_eq (hA : ∀ s t : Spin N, proj A s t = s.val i * t.val i + s.val j * t.val j)
    (S : Finset Site) (f : Site → ℝ) (σ : SpinConfiguration N) :
    plane S f i j σ = ∑ p ∈ S ×ˢ S, f p.1 * f p.2 * proj A (σ p.1) (σ p.2) := by
  simp only [plane, weightedSpin_apply, sq, Finset.sum_mul_sum, Finset.sum_product, hA,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

theorem others_eq (hA : ∀ s t : Spin N, proj Aᶜ s t = ∑ k with k ≠ i ∧ k ≠ j, s.val k * t.val k)
    (S : Finset Site) (f : Site → ℝ) (σ : SpinConfiguration N) :
    others S f i j σ = ∑ p ∈ S ×ˢ S, f p.1 * f p.2 * -proj Aᶜ (σ p.1) (σ p.2) := by
  have h1 (k : Fin N) : weightedSpin S f σ k ^ 2 =
      ∑ p ∈ S ×ˢ S, f p.1 * f p.2 * ((σ p.1).val k * (σ p.2).val k) := by
    rw [weightedSpin_apply, sq, Finset.sum_mul_sum, Finset.sum_product]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  simp only [others, h1, hA, mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- Positive correlation for the blocks of any sum with nonnegative weights. -/
theorem blocks_positive (h : Setting β ν i j) (S : Finset Site) {f : Site → ℝ} (hf : ∀ x, 0 ≤ f x)
    (T : Finset Site) {w : Site → ℝ → ℝ} (hw : ∀ x, Continuous (w x))
    (hp : ∀ x, ∀ u ∈ Set.Icc (-1:ℝ) 1, 0 < w x u) :
    let W : SpinConfiguration N → ℝ := fun σ => ∏ x ∈ T, w x (amp i j x σ)
    Positive ν.toMeasure W (plane S f i j) (others S f i j) ∧
      ∀ x, Positive ν.toMeasure W (plane S f i j) (amp i j x) ∧
        Positive ν.toMeasure W (others S f i j) (amp i j x) ∧
          ∀ y, Positive ν.toMeasure W (amp i j x) (amp i j y) := by
  intro W
  obtain ⟨A, k, D, -, hD⟩ := Stiffness.Slab.exists_planar h.lower h.upper h.ne
  have hA (s t : Spin N) : proj A s t = s.val i * t.val i + s.val j * t.val j := by
    rw [← D.left, hD, hD]
    rfl
  have hB (s t : Spin N) : proj Aᶜ s t = ∑ k with k ≠ i ∧ k ≠ j, s.val k * t.val k := by
    have h1 : proj A s t + proj Aᶜ s t = ∑ k, s.val k * t.val k := Finset.sum_add_sum_compl _ _
    have h2 := Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin N => k ≠ i ∧ k ≠ j)
      fun k => s.val k * t.val k
    have h3 : (Finset.univ.filter fun k : Fin N => ¬(k ≠ i ∧ k ≠ j)) = {i,j} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      tauto
    rw [h3, Finset.sum_pair h.ne] at h2
    rw [hA] at h1
    linarith
  have hN : (2:ℝ) / N ∈ Set.Icc (0:ℝ) 1 := by
    have : (3:ℝ) ≤ N := by exact_mod_cast h.lower
    exact ⟨by positivity, (div_le_one (by linarith)).mpr (by linarith)⟩
  have ha (x : Site) : amp i j x = fun σ : SpinConfiguration N => proj A (σ x) (σ x) + -(2 / N) :=
    funext fun σ => by rw [hA, amp]; ring
  let w' (a : T) (t : ℝ) := w a (t + -(2 / N))
  have hW : W = fun σ => ∏ a : T, w' a (proj A (σ a) (σ a)) := funext fun σ => by
    simp only [W, ha, w']
    exact (Finset.prod_coe_sort T fun x => w x (proj A (σ x) (σ x) + -(2 / N))).symm
  have hw' (a : T) : Continuous (w' a) := (hw a).comp (continuous_id.add continuous_const)
  have hp' (a : T) : ∀ t ∈ Set.Icc (0:ℝ) 1, 0 < w' a t := fun t ht =>
    hp a _ ⟨by linarith [ht.1, hN.2], by linarith [ht.2, hN.1]⟩
  have hs := state_blocks h.state D (fun a : T => a.val) hw' hp'
  have hWc : Continuous W := by
    rw [hW]
    exact continuous_finsetProd _ fun a _ => (hw' a).comp (continuous_block A _ _)
  simp only [← hW] at hs
  have cA := continuous_block (N := N) A
  have cB (x y : Site) := (continuous_block (N := N) Aᶜ x y).neg
  have hff (p : Site × Site) (_ : p ∈ S ×ˢ S) : 0 ≤ f p.1 * f p.2 := mul_nonneg (hf _) (hf _)
  have camp (x : Site) : Continuous (amp (N := N) i j x) := by
    rw [ha]
    exact (cA x x).add continuous_const
  have shift {F : SpinConfiguration N → ℝ} (hF : Continuous F) (x : Site)
      (hq : Positive ν.toMeasure W F fun σ => proj A (σ x) (σ x)) :
      Positive ν.toMeasure W F (amp i j x) := by
    rw [ha]
    exact positive_symm (positive_add_const hWc (cA x x) hF _ (positive_symm hq))
  have hP : plane S f i j = fun σ => ∑ p ∈ S ×ˢ S, f p.1 * f p.2 * proj A (σ p.1) (σ p.2) :=
    funext fun σ => plane_eq hA S f σ
  have hQ : others S f i j = fun σ => ∑ p ∈ S ×ˢ S, f p.1 * f p.2 * -proj Aᶜ (σ p.1) (σ p.2) :=
    funext fun σ => others_eq hB S f σ
  refine ⟨?_, fun x => ⟨?_, ?_, fun y => ?_⟩⟩
  · rw [hP]
    refine positive_sum hWc (continuous_others S f i j) _ hff (fun p => cA _ _) fun p _ => ?_
    rw [hQ]
    exact positive_symm (positive_sum hWc (cA _ _) _ hff (fun p => cB _ _) fun q _ =>
      positive_symm (hs p.1 p.2 q.1 q.2).1)
  · refine shift (continuous_plane S f i j) x ?_
    rw [hP]
    exact positive_sum hWc (cA _ _) _ hff (fun p => cA _ _) fun p _ => (hs p.1 p.2 x x).2.1
  · refine shift (continuous_others S f i j) x ?_
    rw [hQ]
    exact positive_sum hWc (cA _ _) _ hff (fun p => cB _ _) fun p _ => (hs p.1 p.2 x x).2.2
  · refine shift (camp x) y ?_
    rw [ha x]
    exact positive_add_const hWc (cA x x) (cA y y) _ (hs x x y y).2.1

theorem source_positive (h : Setting β ν i j) : SourcePositive i j ν := by
  intro φ hφ R hR T w hw hp
  obtain ⟨S, -, hS⟩ := exists_sites (N := N) hφ.compact hR
  rw [front_eq hS, rest_eq hS]
  exact blocks_positive h S (fun x => hφ.nonneg _) T hw hp

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source
end
