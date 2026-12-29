module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Conserved.Density

/-! # The Ward identity of a spectator resolved by magnetic pairs

Both ends of a narrow pair lie on the same side of the sphere as their
center. The flux of the finite rule converges to the flux of the limiting
word, so a Ward identity passes to the limit once its response does. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Conserved

open Critical.Interaction hiding radius
open Critical QFTInfra.CFT QFTInfra.Foundation QFTInfra.Field.CorrelationFunction
open Filter Function
open scoped Topology ContDiff
open MeasureTheory Set

variable {ι κ : Type} [Fintype ι] [Fintype κ] {L : Type*} {Δ Bj Bt : ℝ} {P : Current.Mixed}
  {Q : ScalarStressKernel 2 (Fin 2)} {G : Mixed} {n : ℕ} {s : Label} {c : κ → Label}
  {φ : κ → Point 2 → Point 2 → ℝ} {p : Point 2} {r : ℝ}

/-- A displacement of small width keeps a point on its side of the sphere. -/
theorem side_eventually {a : Point 2} (h : radius (a - p) ≠ r) (u : Point 2) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, radius (a + t • u - p) ≠ r ∧
      (radius (a + t • u - p) < r ↔ radius (a - p) < r) := by
  have hc : Tendsto (fun t : ℝ => radius (a + t • u - p)) (𝓝[>] 0) (𝓝 (radius (a - p))) := by
    have hu : Continuous fun t : ℝ => radius (a + t • u - p) :=
      Stress.Geometry.continuous_radius.comp
        ((continuous_const.add (continuous_id.smul continuous_const)).sub continuous_const)
    have h0 := hu.tendsto 0
    rw [zero_smul, add_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  rcases h.lt_or_gt with h | h
  · filter_upwards [hc.eventually_lt_const h] with t ht
    exact ⟨ht.ne, iff_of_true ht h⟩
  · filter_upwards [hc.eventually_const_lt h] with t ht
    exact ⟨ht.ne', iff_of_false ht.not_gt h.not_gt⟩

/-- A narrow pair does not meet the sphere or the other insertions, and
its two ends lie on the same side as the center. -/
def Narrow (x : Config 2 (n+1)) (p : Point 2) (r : ℝ) (u : Point 2) : Prop :=
  Injective (spread u x) ∧ (∀ k, radius (spread u x k - p) ≠ r) ∧
    (radius (x 0 + u - p) < r ↔ radius (x 0 - p) < r) ∧
      (radius (x 0 - u - p) < r ↔ radius (x 0 - p) < r)

theorem narrow_eventually (R : Rule ι) {x : Config 2 (n+1)} (hx : Injective x)
    (ha : ∀ k, radius (x k - p) ≠ r) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ i, Narrow x p r (h • R.direction i) := by
  refine eventually_all.mpr fun i => ?_
  filter_upwards [spread_eventually hx (R.nonzero i), side_eventually (ha 0) (R.direction i),
    side_eventually (ha 0) (-R.direction i)] with h h₀ h₁ h₂
  rw [smul_neg, ← sub_eq_add_neg] at h₂
  exact ⟨h₀, Fin.cases h₁.1 (Fin.cases h₂.1 fun k => ha k.succ), h₁.2, h₂.2⟩

/-- The flux of the finite rule converges to the flux with the limiting insertion. -/
theorem density_limit (hs : IsSplit Δ Bj Bt P Q G)
    (hφ : ∀ k, Continuous fun q : Point 2 × Point 2 => φ k q.1 q.2) {R : Rule ι}
    (hR : R.Splits G s) (l : Fin n → Label) {x : Config 2 (n+1)} (hx : Injective x) (hr : 0 < r)
    (ha : ∀ k, radius (x k - p) ≠ r) :
    Tendsto (fun h => R.amplitude h * ∑ i, R.weight i * ∫ y in {y : Point 2 | radius y < r},
      density G c φ (R.word i l) (spread (h • R.direction i) x) p r y) (𝓝[>] 0)
      (𝓝 (∫ y in {y : Point 2 | radius y < r}, density G c φ (Fin.cons s l) x p r y)) := by
  let B : Set (Point 2) := {y | radius y < r}
  let Z (N : Point 2) : Config 2 (n+2) := (Fin.cons (p + r • N) x : Config 2 (n+2)) ∘ Equiv.swap 0 1
  have hZ : Continuous Z := by
    refine continuous_pi fun i => ?_
    have hu : Continuous fun N : Point 2 => (Fin.cons (p + r • N) x : Config 2 (n+2)) :=
      (continuous_const.add (continuous_const_smul r)).finCons
        (A := fun _ : Fin (n+2) => Point 2) continuous_const
    exact (continuous_apply _).comp hu
  have hi (N) (hN : N ∈ sphere) : Injective (Z N) :=
    (sphere_injective hx hr ha hN).comp (Equiv.swap (0 : Fin (n+2)) 1).injective
  have hA : IsCompact (Z '' sphere) := sphere_compact.image hZ
  have hAi : ∀ y ∈ Z '' sphere, Injective y := by
    rintro _ ⟨N, hN, rfl⟩
    exact hi N hN
  have hU (k : κ) := hR (n+1) (Fin.cons (c k) l) [] (Z '' sphere) hA hAi
  let V (h : ℝ) (N : Point 2) : ℝ :=
    ∑ k, φ k (p + r • N) N * R.value G h (Fin.cons (c k) l) (Z N)
  have hG (N) (hN : N ∈ sphere) : surface G c φ (Fin.cons s l) x p r N =
      ∑ k, φ k (p + r • N) N * G (n+2) (Fin.cons s (Fin.cons (c k) l)) (Z N) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    have hp := hs.permutation (n+2) (Fin.cons (c k) (Fin.cons s l)) _
      (sphere_injective hx hr ha hN) (Equiv.swap 0 1)
    rw [cons_swap] at hp
    rw [hp]
  have hV (h : ℝ) (hh : ∀ i, Narrow x p r (h • R.direction i)) (N) (hN : N ∈ sphere) :
      R.amplitude h * ∑ i, R.weight i *
        surface G c φ (R.word i l) (spread (h • R.direction i) x) p r N = V h N := by
    simp only [V, surface, Rule.value, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
    have hj := sphere_injective (hh i).1 hr (hh i).2.1 hN
    let e : Config 2 (n+3) := spread (h • R.direction i) (Z N)
    have he : e ∘ rotor n = Fin.cons (p + r • N) (spread (h • R.direction i) x) := by
      have hz : Z N = Fin.cons (x 0) (Fin.cons (p + r • N) (Fin.tail x)) := by
        have h₁ := cons_swap (p + r • N) (x 0) (Fin.tail x)
        rwa [Fin.cons_self_tail] at h₁
      simp only [e]
      rw [hz, spread, Fin.cons_zero, Fin.tail_cons, cons_rotor, spread]
    have hi : Injective e := by
      rw [← he] at hj
      exact ((Equiv.injective_comp (rotor n) e).mp hj)
    have hp := hs.permutation (n+3) (R.word i (Fin.cons (c k) l)) e hi (rotor n)
    rw [he, Rule.word, cons_rotor] at hp
    rw [Rule.word, hp]
    simp only [e, Rule.word]
    ring
  have hb : ∃ C : ℝ, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ N ∈ sphere, ‖V h N‖ ≤ C := by
    have h₁ (k : κ) : ∃ C : ℝ, ∀ N ∈ sphere, ‖φ k (p + r • N) N‖ ≤ C :=
      sphere_compact.exists_bound_of_continuousOn ((hφ k).comp
        ((continuous_const.add (continuous_const_smul r)).prodMk continuous_id)).continuousOn
    have h₂ (k : κ) : ∃ C : ℝ, ∀ y ∈ Z '' sphere,
        ‖G (n+2) (Fin.cons s (Fin.cons (c k) l)) y‖ ≤ C :=
      hA.exists_bound_of_continuousOn ((hs.smooth _ _).continuousOn.mono hAi)
    choose C hC using h₁
    choose D hD using h₂
    refine ⟨∑ k, C k * (1 + D k), ?_⟩
    filter_upwards [eventually_all.mpr fun k =>
      Metric.tendstoUniformlyOn_iff.mp (hU k) 1 one_pos] with h hh N hN
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_mul]
    have h₃ := hh k (Z N) ⟨N, hN, rfl⟩
    rw [dist_comm, dist_eq_norm] at h₃
    refine mul_le_mul (hC k N hN) ?_ (norm_nonneg _) ((norm_nonneg _).trans (hC k N hN))
    exact (norm_le_norm_sub_add _ _).trans (add_le_add h₃.le (hD k _ ⟨N, hN, rfl⟩))
  obtain ⟨C, hC⟩ := hb
  let T (h : ℝ) (y : Point 2) : ℝ := R.amplitude h * ∑ i, R.weight i *
    density G c φ (R.word i l) (spread (h • R.direction i) x) p r y
  have hn := narrow_eventually R hx ha
  have hTi (h : ℝ) (hh : ∀ i, Narrow x p r (h • R.direction i)) (i : ι) :
      IntegrableOn (density G c φ (R.word i l) (spread (h • R.direction i) x) p r) B :=
    density_integrable hs hφ _ (hh i).1 hr (hh i).2.1
  have h₀ : ∀ᵐ y ∂(volume : Measure (Point 2)).restrict B, y ≠ 0 :=
    ae_restrict_of_ae (volume.ae_ne 0)
  have hl : Tendsto (fun h => ∫ y in B, T h y) (𝓝[>] 0)
      (𝓝 (∫ y in B, density G c φ (Fin.cons s l) x p r y)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => C) ?_ ?_
      (integrableOn_const (ball_finite r)) ?_
    · filter_upwards [hn] with h hh
      exact ((integrable_finsetSum _ fun i _ =>
        (hTi h hh i).const_mul (R.weight i)).const_mul _).aestronglyMeasurable
    · filter_upwards [hn, hC] with h hh hc
      filter_upwards [h₀] with y hy
      exact (congrArg norm (hV h hh _ (normal_mem hy))).le.trans (hc _ (normal_mem hy))
    · filter_upwards [h₀] with y hy
      have hN := normal_mem hy
      have ht : Tendsto (fun h => V h ((radius y)⁻¹ • y)) (𝓝[>] 0)
          (𝓝 (density G c φ (Fin.cons s l) x p r y)) := by
        rw [density, hG _ hN]
        exact tendsto_finsetSum _ fun k _ => ((hU k).tendsto_at ⟨_, hN, rfl⟩).const_mul _
      refine ht.congr' ?_
      filter_upwards [hn] with h hh
      exact (hV h hh _ hN).symm
  refine hl.congr' ?_
  filter_upwards [hn] with h hh
  simp only [T]
  rw [integral_const_mul, integral_finsetSum _ fun i _ => (hTi h hh i).const_mul (R.weight i)]
  exact congrArg (R.amplitude h * ·) (Finset.sum_congr rfl fun i _ => integral_const_mul _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Conserved
end
