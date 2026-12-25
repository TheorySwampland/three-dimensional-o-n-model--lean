module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Constant.Family

/-! The centered reflected square of a shape at a scale `ω` in a plane at distance `D` is
`O(ω / D)`, with a constant which depends on the number of labels only, item 7 of the
survey. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory
open QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Prediction (Family Cap estimate)
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped ComplexConjugate Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- The reflected square of a word. -/
theorem echo_value (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ)
    (W : List Atom) (m : Normal) (u : ℤ) :
    echo ν m u (value i j ν R W) = mean i j ν R (W ++ mirrored (m.mirror u) W) := by
  rw [← mean_mirrored]
  exact integral_re (((continuous_value i j ν R W).mul (Complex.continuous_conj.comp
    ((continuous_value i j ν R W).comp (continuous_mirror m u)))).integrable_of_hasCompactSupport
      (.of_compactSpace _))

/-- The reflected square of a shape. -/
theorem echo_shape (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hf : IsFree i j ν)
    (hr : Regular i j ν) (hn : Null i j ν) (hp : Positive i j ν) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (κ : Fin n → Bool) (w : Fin n → ℝ) (τ : ℝ), 0 < τ → (∀ k, 0 ≤ w k) →
      ∀ᶠ R : ℕ in atTop, ∀ (a : Fin n → Atom) (m : Normal) (u : ℤ), Shape κ w τ R a →
        (∀ k l, ∀ x ∈ (a k).region, ∀ y ∈ (a l).region, τ * R ≤ dist x (m.mirror u y)) →
          |mean i j ν R (List.ofFn a ++ mirrored (m.mirror u) (List.ofFn a))| ≤
            C * Shape.price κ w τ ^ 2 := by
  obtain ⟨C,hC,h1⟩ := sharp_append h hij hf hr hn hp (n + n) 0 one_pos 0
  refine ⟨C,hC,fun κ w τ hτ hw => ?_⟩
  filter_upwards [h1 (Fin.append κ κ) (Fin.append w w) τ 0 hτ (append_nonneg hw hw)]
    with R h2 a m u ha hd
  have h3 := h2 _ [] (ha.append (ha.push (m.mirror_isometry u)).flip fun k l x hx y hy => by
    obtain ⟨z,hz,rfl⟩ := region_mirrored hy
    exact hd k l x hx z hz) le_rfl ⟨by simp,List.Pairwise.nil⟩ (by simp)
  rw [List.append_nil,List.ofFn_fin_append,Shape.price_append,← sq] at h3
  rwa [mirrored_ofFn]

/-- The distant estimate for a shape. -/
theorem distant (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hf : IsFree i j ν)
    (hr : Regular i j ν) (hn : Null i j ν) (hp : Positive i j ν) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (κ : Fin n → Bool) (w : Fin n → ℝ) (τ ω D : ℝ), 0 < τ → (∀ k, 0 ≤ w k) →
      τ ≤ ω → 8 * ω ≤ D → ∀ᶠ R : ℕ in atTop, ∀ (a : Fin n → Atom) (x : Site) (b : Fin 3) (u : ℤ),
        Shape κ w τ R a → (∀ k, ∀ y ∈ (a k).region, dist y x ≤ ω * R) →
          D * R ≤ |(u:ℝ) - 2 * x b| →
            echo ν (.axis b) u (fun σ => value i j ν R (List.ofFn a) σ -
              (mean i j ν R (List.ofFn a) : ℂ)) ≤ C * Shape.price κ w τ ^ 2 * (ω / D) := by
  obtain ⟨K,hK,hE⟩ := estimate (Spin N)
  obtain ⟨C,hC,h1⟩ := echo_shape h hij hf hr hn hp n
  refine ⟨24 * (K * C),by positivity,fun κ w τ ω D hτ hw hτω hD => ?_⟩
  have hω : 0 < ω := hτ.trans_le hτω
  have hD0 : 0 < D := by linarith
  filter_upwards [h1 κ w τ hτ hw,(tendsto_natCast_atTop_atTop.const_mul_atTop hω).eventually_ge_atTop 1]
    with R h2 hR a x b u ha hx hu
  -- the scales on the lattice
  have hR0 : (0:ℝ) < R := by
    by_contra h0
    have : (R:ℝ) = 0 := le_antisymm (not_lt.mp h0) (Nat.cast_nonneg _)
    rw [this,mul_zero] at hR
    linarith
  let r := ⌈ω * R⌉₊
  have hr1 : ω * R ≤ r := Nat.le_ceil _
  have hr2 : (r:ℝ) ≤ 2 * (ω * R) := by linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ ω * R)]
  let l := 3 * r
  let d := ⌊D * R⌋₊
  have hDR : 8 * (ω * R) ≤ D * R := by
    rw [← mul_assoc]
    gcongr
  have hd1 : (d:ℝ) ≤ D * R := Nat.floor_le (by linarith)
  have hd2 : D * R / 2 ≤ d := by linarith [Nat.lt_floor_add_one (D * R)]
  have hl : (l:ℝ) ≤ 6 * (ω * R) := by
    simp only [l]
    push_cast
    linarith
  have hld : l ≤ d := by
    refine Nat.le_floor (hl.trans (by linarith))
  have hr0 : 0 < r := Nat.ceil_pos.mpr (by linarith)
  have hl0 : 0 < l := by omega
  have hd0 : (0:ℝ) < d := by exact_mod_cast hl0.trans_le hld
  -- the family
  set Q := ∏ k, (w k / unit i j ν R (κ k))
  have hQ : 0 ≤ Q := Finset.prod_nonneg fun k _ => div_nonneg (hw k) (unit_pos h hij R _).le
  let c := (Q + 1)⁻¹
  have hc : 0 < c := by positivity
  have hcQ : c * Q ≤ 1 := by
    simp only [c]
    rw [inv_mul_le_iff₀ (by positivity)]
    linarith
  have hF : Family ν.toMeasure r (signals i j ν κ w τ R r c) := family h hij hc.le hcQ
  have hP := Shape.price_nonneg (κ := κ) hτ hw
  have hcap : Cap ν.toMeasure (signals i j ν κ w τ R r c) l (c ^ 2 * (C * Shape.price κ w τ ^ 2)) := by
    rintro e _ ⟨a',b',ha',rfl⟩
    rw [reflectedCov_scale]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h3 (k : Fin n) (y : Site) (hy : y ∈ (a' k).region) (q : Fin 3) : |(y q : ℝ)| ≤ r := by
      have h4 := ha'.2 k y hy
      rw [dist_zero_right] at h4
      refine le_trans ?_ h4
      have h5 := norm_le_pi_norm y q
      rwa [Int.norm_eq_abs] at h5
    have h6 (k : Fin n) (y : Site) (hy : y ∈ (a' k).region) : (Normal.axis e).ht y ≤ (l:ℤ) := by
      have h7 := (abs_le.mp (h3 k y hy e)).2
      have h8 : y e ≤ (r:ℤ) := by exact_mod_cast h7
      rw [Normal.axis_ht]
      simp only [l]
      push_cast
      omega
    refine (reflectedCov_le_echo h (.inl fun d hd y hy => ?_) b').trans ?_
    · obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hd
      exact h6 k y hy
    · rw [echo_value]
      refine (le_abs_self _).trans (h2 a' (.axis e) l ha'.1 fun k k' y hy z hz => ?_)
      have h7 := (Normal.axis e).ht_bound y ((Normal.axis e).mirror l z)
      rw [Normal.ht_mirror,Normal.axis_ht,Normal.axis_ht] at h7
      have h8 := (abs_le.mp h7).1
      have h9 := (abs_le.mp (h3 k y hy e)).2
      have h10 := (abs_le.mp (h3 k' z hz e)).2
      have h11 : τ * R ≤ ω * R := by gcongr
      have h12 : (l:ℝ) = 3 * r := by
        simp only [l]
        push_cast
        ring
      push_cast at h8
      linarith
  have hrate := hE hF (by omega : 2 * r ≤ l) hl0 (by positivity) hcap d hld
  have hcov (b' : Bool) : (Normal.axis b).reflectedCov ν.toMeasure u
      (fun σ => part b' (value i j ν R (List.ofFn a) σ)) ≤
        K * (C * Shape.price κ w τ ^ 2) * l / d := by
    have hX : signals i j ν κ w τ R r c x fun σ => c * part b' (value i j ν R (List.ofFn a) σ) :=
      ⟨a,b',⟨ha,fun k y hy => (hx k y hy).trans hr1⟩,rfl⟩
    have h3 := (hrate.translated hF (by omega : 2 * r ≤ d) hX b (u := u) (by
      have h4 : (d:ℝ) ≤ |(u:ℝ) - 2 * x b| := hd1.trans hu
      rw [Normal.axis_ht]
      exact_mod_cast h4)).2
    rw [reflectedCov_scale] at h3
    have hc2 : 0 < c ^ 2 := by positivity
    refine le_of_mul_le_mul_left (h3.trans_eq ?_) hc2
    ring
  rw [echo_center h hij]
  refine (add_le_add (hcov true) (hcov false)).trans ?_
  have h3 : (l:ℝ) / d ≤ 12 * (ω / D) := by
    rw [div_le_iff₀ hd0]
    have h4 : 12 * (ω / D) * (D * R / 2) = 6 * (ω * R) := by field_simp; norm_num
    have h5 : 12 * (ω / D) * (D * R / 2) ≤ 12 * (ω / D) * d := by gcongr
    linarith
  calc _ = 2 * (K * (C * Shape.price κ w τ ^ 2)) * ((l:ℝ) / d) := by ring
    _ ≤ 2 * (K * (C * Shape.price κ w τ ^ 2)) * (12 * (ω / D)) := by gcongr
    _ = _ := by ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
