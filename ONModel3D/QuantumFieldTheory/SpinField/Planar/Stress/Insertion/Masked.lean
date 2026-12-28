module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Cutoff

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical Critical.Interaction QFTInfra.Foundation QFTInfra.CFT
open Filter MeasureTheory
open scoped Topology ContDiff

/-! Separated approximants to the contact insertion. Both the lattice and
the continuum can use the same cutoff of the full configuration. -/

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ B : ℝ} {n : ℕ}
  {f : Fin n → SpinTest 2} {A : Point 2 → Tensor}
  {mask : ℕ → Config 2 (n + 1) → ℝ}

namespace Insertion

theorem continuous_cons (n : ℕ) :
    Continuous (fun p : Point 2 × Config 2 n => (Fin.cons p.1 p.2 : Config 2 (n+1))) :=
  continuous_fst.finCons (A := fun _ : Fin (n+1) => Point 2) continuous_snd

/-- The cutoff restricts the product of supports to a compact family of
distinct centers. No control is required outside this family. -/
theorem masked_dominator (hb : HasSplitBound G Δ B)
    (hf : ∀ i, HasCompactSupport ⇑(f i)) (hA : IsWindow A)
    (hm : CutsCollision mask) (j : ℕ) :
    ∃ b : Point 2 × Config 2 n → ℝ, Integrable b ∧ ∀ᶠ h in 𝓝[>] 0,
      ∀ p : Point 2 × Config 2 n,
        ‖mask j (Fin.cons p.1 p.2) * splitDensity G Δ B f A h p‖ ≤ b p := by
  let L := testSupport f A ∩
    (fun p : Point 2 × Config 2 n => Fin.cons p.1 p.2) ⁻¹' tsupport (mask j)
  have hL : IsCompact L := (testSupport_compact hf hA).inter_right
    ((isClosed_tsupport _).preimage (continuous_cons n))
  obtain ⟨C, hC⟩ := split_density_bound hb hA f hL fun _ hp => (hm j).2 _ hp.2
  obtain ⟨M, hM⟩ := hL.exists_bound_of_continuousOn
    ((hm j).1.comp (continuous_cons n)).continuousOn
  refine ⟨L.indicator (fun _ => |M| * C),
    (integrableOn_const hL.measure_lt_top.ne).integrable_indicator hL.measurableSet, ?_⟩
  filter_upwards [hC] with h hh p
  by_cases hp : p ∈ L
  · rw [Set.indicator_of_mem hp, norm_mul]
    exact mul_le_mul ((hM p hp).trans (le_abs_self _)) (hh p hp)
      (norm_nonneg _) (abs_nonneg _)
  rw [Set.indicator_of_notMem hp]
  by_cases hw : p ∈ testSupport f A
  · have hnot : Fin.cons p.1 p.2 ∉ tsupport (mask j) := fun hx => hp ⟨hw, hx⟩
    rw [image_eq_zero_of_notMem_tsupport hnot, zero_mul, norm_zero]
  · rw [splitDensity_outside G Δ B h hw, mul_zero, norm_zero]

end Insertion

/-- At each fixed cutoff, splitting under the integral gives exactly the
cutoff applied to the mixed kernel. -/
theorem CutsCollision.masked_limit (hm : CutsCollision mask)
    (hs : HasPointSplitting G Δ B) (hb : HasSplitBound G Δ B)
    (hf : ∀ i, HasCompactSupport ⇑(f i)) (hA : IsWindow A)
    (hi : ∀ᶠ h in 𝓝[>] 0, Integrable (splitDensity G Δ B f A h)) (j : ℕ) :
    let m := fun p : Point 2 × Config 2 n => mask j (Fin.cons p.1 p.2)
    let density := spinTestDensity f fun x l y =>
      G (n + 1) (Fin.cons (.inr (A x)) (.inl ∘ l)) (Fin.cons x y)
    (∀ᶠ h in 𝓝[>] 0, Integrable (fun p => m p * splitDensity G Δ B f A h p)) ∧
      Integrable (fun p => m p * density p) ∧
      Tendsto (fun h => ∫ p, m p * splitDensity G Δ B f A h p) (𝓝[>] 0)
        (𝓝 (∫ p, m p * density p)) := by
  intro m density
  obtain ⟨b, hb', hbound⟩ := Insertion.masked_dominator hb hf hA hm j
  have hc : Continuous m := (hm j).1.comp (Insertion.continuous_cons n)
  have hmeas : ∀ᶠ h in 𝓝[>] 0, AEStronglyMeasurable
      (fun p => m p * splitDensity G Δ B f A h p) volume :=
    hi.mono fun _ ih => hc.aestronglyMeasurable.mul ih.aestronglyMeasurable
  refine ⟨?_, Insertion.dominated_limit hb' hmeas hbound ?_⟩
  · filter_upwards [hmeas, hbound] with h hh h'
    exact hb'.mono' hh (Eventually.of_forall h')
  · filter_upwards [Insertion.ae_test_limit (ae_injective_cons n) hs f hA] with p hp
    exact hp.const_mul (m p)

/-- Error of the full point-split integral relative to the separated continuum
approximant. The cutoff is chosen first, followed by the splitting width. -/
theorem SplitTail.approx (ht : SplitTail G Δ B f A mask)
    (hi : ∀ᶠ h in 𝓝[>] 0, Integrable (splitDensity G Δ B f A h))
    (hs : HasPointSplitting G Δ B) (hb : HasSplitBound G Δ B)
    (hf : ∀ i, HasCompactSupport ⇑(f i)) (hA : IsWindow A) (hm : CutsCollision mask) :
    let density := spinTestDensity f fun x l y =>
      G (n + 1) (Fin.cons (.inr (A x)) (.inl ∘ l)) (Fin.cons x y)
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ᶠ h in 𝓝[>] 0,
      dist (∫ p, splitDensity G Δ B f A h p)
        (∫ p : Point 2 × Config 2 n, mask j (Fin.cons p.1 p.2) * density p) < ε := by
  intro density ε hε
  filter_upwards [ht (ε/2) (half_pos hε)] with j hj
  obtain ⟨hi', _, hlim⟩ := hm.masked_limit hs hb hf hA hi j
  filter_upwards [hi, hi', hj, Metric.tendsto_nhds.mp hlim (ε/2) (half_pos hε)]
    with r hr hr' htail herr
  have hdiff : dist (∫ p, splitDensity G Δ B f A r p)
      (∫ p : Point 2 × Config 2 n, mask j (Fin.cons p.1 p.2) * splitDensity G Δ B f A r p)
        < ε / 2 := by
    rw [Real.dist_eq, ← integral_sub hr hr']
    simpa only [sub_mul, one_mul] using htail
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add hdiff herr).trans_eq (add_halves ε))

/-- Existence of the integral limit uses only a signed tail estimate.
The limiting functional need never be preselected. -/
theorem SplitTail.exists_limit (ht : SplitTail G Δ B f A mask)
    (hi : ∀ᶠ h in 𝓝[>] 0, Integrable (splitDensity G Δ B f A h))
    (hs : HasPointSplitting G Δ B) (hb : HasSplitBound G Δ B)
    (hf : ∀ i, HasCompactSupport ⇑(f i)) (hA : IsWindow A) (hm : CutsCollision mask) :
    ∃ t : ℝ, Tendsto (fun h => ∫ p, splitDensity G Δ B f A h p) (𝓝[>] 0) (𝓝 t) := by
  apply cauchy_map_iff_exists_tendsto.mp
  refine Metric.cauchy_iff.mpr ⟨inferInstance, ?_⟩
  intro ε hε
  obtain ⟨j, hj⟩ := (ht.approx hi hs hb hf hA hm (ε/2) (half_pos hε)).exists
  let density := spinTestDensity f fun x l y =>
    G (n + 1) (Fin.cons (.inr (A x)) (.inl ∘ l)) (Fin.cons x y)
  let c := ∫ p : Point 2 × Config 2 n, mask j (Fin.cons p.1 p.2) * density p
  refine ⟨Metric.ball c (ε / 2), hj, ?_⟩
  intro x hx y hy
  have hy' : dist c y < ε / 2 := by rw [dist_comm]; exact hy
  exact (dist_triangle x c y).trans_lt
    ((add_lt_add (Metric.mem_ball.mp hx) hy').trans_eq (add_halves ε))

/-- Read the same smeared stress tensor by sending the separated cutoff away. -/
theorem SplitTail.tendsto {T : Insertion} (ht : SplitTail G Δ B f A mask)
    (hi : IsStressInsertion G Δ B T) (hs : HasPointSplitting G Δ B)
    (hb : HasSplitBound G Δ B) (hf : ∀ i, HasCompactSupport ⇑(f i))
    (hA : IsWindow A) (hm : CutsCollision mask) :
    Tendsto (fun j => ∫ p : Point 2 × Config 2 n, mask j (Fin.cons p.1 p.2) *
      spinTestDensity f (fun x l y =>
        G (n+1) (Fin.cons (.inr (A x)) (.inl ∘ l)) (Fin.cons x y)) p) atTop (𝓝 (T n f A)) := by
  obtain ⟨hint, hlim⟩ := hi.limit n f hf A hA
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [ht.approx hint hs hb hf hA hm (ε/2) (half_pos hε)] with j hj
  obtain ⟨r, hr, hr'⟩ := (hj.and (Metric.tendsto_nhds.mp hlim (ε/2) (half_pos hε))).exists
  rw [dist_comm] at hr
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add hr hr').trans_eq (add_halves ε))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
