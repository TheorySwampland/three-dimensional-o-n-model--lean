module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Pair.Estimate

/-!
# Decay of the functional on two centered even words

The fields two and three of the source, for the lattice means and the
limiting functional of an extremal sequence. The constants depend on the
two words only.

-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector

open Critical NonGaussian MeasureTheory Filter
open Stress.Fixed Stress.Fixed.Construction
open QFTInfra.LatticeMaximalCorrelation (shift)
open Critical.Interaction hiding radius
open Scaling
open Mesh.Grid (centered)
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction QFTInfra.Foundation
open Stress.Fixed.Construction.Response (mesh)
open Stress.Fixed.Gap.Screen.Flow (BoundedPrediction)
open Lattice.Bound (Base)
open Scaling.Collision (cell)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {z : Spacing → Spacing} {μ : FieldLaw 2} {F : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ} {m a b : ℕ}
  {η g C₀ : ℝ} {r h : ℕ → ℕ} {A : ℕ → ℝ}

private theorem powers {d g : ℝ} (hd : 0 < d) (p : ℝ) :
    (160 / d) ^ p * ((160 / d) ^ g * (160 / d) ^ g) = 160 ^ (p + 2 * g) * d ^ (-(p + 2 * g)) := by
  have h : 0 < 160 / d := by positivity
  rw [← Real.rpow_add h, ← Real.rpow_add h, Real.div_rpow (by norm_num) hd.le,
    Real.rpow_neg hd.le, div_eq_mul_inv, ← two_mul]

private theorem extent_bound {p q : Point 2} {R d : ℝ} (hp : ‖p‖ ≤ R) (hq : ‖q‖ ≤ R)
    (h : d ≤ dist p q) : d ≤ 2 * R := by
  have h₁ := norm_sub_le p q
  rw [← dist_eq_norm] at h₁
  linarith

/-- One bond and two centered even words. -/
theorem Extremal.three (he : Extremal ν a b η r h A) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hl : IsConformalScalingLimit ν S z μ F W K Δ) (ht : BoundedTwist)
    (hp : BoundedPrediction) (hG : Gains ν g C₀) (hg : 1 < g) (hC : 0 < C₀)
    (hc : ∀ i p, functional ν z a b r h (Functional.bondAt i p) = 0) :
    ∀ P Q : Functional.Word, Functional.Magnetic P → Functional.Magnetic Q →
      Functional.Separated P → Functional.Separated Q →
      Even (Multiset.card P) → Even (Multiset.card Q) → ∃ C d₀ : ℝ, 0 < C ∧ 1 ≤ d₀ ∧
      ∀ (i : Fin 3) (u x y : Point 2) (R d : ℝ), d₀ ≤ d → ‖u‖ ≤ R → ‖x‖ ≤ R → ‖y‖ ≤ R →
        d ≤ dist u x → d ≤ dist u y → d ≤ dist x y →
        |functional ν z a b r h
            (Functional.bondAt i u + Functional.shift x P + Functional.shift y Q) -
          means ν z P * functional ν z a b r h (Functional.bondAt i u + Functional.shift y Q) -
          means ν z Q * functional ν z a b r h (Functional.bondAt i u + Functional.shift x P)| ≤
            C * R ^ 2 * d ^ (-(2 + 2 * g)) := by
  intro P Q hP hQ hP' hQ' eP eQ
  obtain ⟨m, l, v, rfl⟩ := Functional.exists_word hP
  obtain ⟨n, k, w, rfl⟩ := Functional.exists_word hQ
  have hm : Even m := by simpa [Functional.word] using eP
  have hn : Even n := by simpa [Functional.word] using eQ
  have hv := (Functional.word_separated _ _).mp hP'
  have hw := (Functional.word_separated _ _).mp hQ'
  have hg₀ : 0 ≤ g := zero_le_one.trans hg.le
  obtain ⟨V, hV, hval⟩ := he.blocks_value hν ht 3
  obtain ⟨D₀, hD₀, h₀⟩ := bond_fades he ht hp z
  obtain ⟨D₁, s, hD₁, hs, h₁⟩ := cluster_fades he hν hS hl ht hG hg₀ hC hm l hv
  obtain ⟨D₂, t, hD₂, ht', h₂⟩ := cluster_fades he hν hS hl ht hG hg₀ hC hn k hw
  refine ⟨V * (D₀ * D₁ * D₂ * 160 ^ (2 + 2 * g)), 2560 + 160 * s + 160 * t + ‖v‖ + ‖w‖,
    by positivity, by linarith [norm_nonneg v, norm_nonneg w], ?_⟩
  intro i u x y R d hd hu hx hy hux huy hxy
  have nv := norm_nonneg v
  have nw := norm_nonneg w
  have hd₀ : 0 < d := by linarith
  let P := Functional.word (.inl ∘ l) v
  let Q := Functional.word (.inl ∘ k) w
  let X : Fin 3 → ℕ → Observable := ![fun j => slot z (r j) (.inr i),
    fun j => centered ν (cluster z l v x (r j)), fun j => centered ν (cluster z k w y (r j))]
  obtain ⟨hT, hb⟩ := hval X ![2, g, g] ![D₀, D₁, D₂] ![16, s, t]
    (fun q => by fin_cases q; exacts [h₀ i, h₁ x, h₂ y])
    (fun q => by fin_cases q; exacts [zero_le_two, hg₀, hg₀])
    (fun q => by fin_cases q; exacts [hD₀.le, hD₁.le, hD₂.le]) ![u, x, y] R d (by linarith)
    (fun q => by
      fin_cases q
      · change 160 * (16 : ℝ) ≤ d
        linarith
      · change 160 * s ≤ d
        linarith
      · change 160 * t ≤ d
        linarith) (extent_bound hu hx hux)
    (fun q => by fin_cases q; exacts [hu, hx, hy])
    (fun q q' hq => by
      fin_cases q <;> fin_cases q' <;> first
        | exact absurd rfl hq
        | exact hux
        | exact huy
        | exact hxy
        | exact hux.trans_eq (dist_comm _ _)
        | exact huy.trans_eq (dist_comm _ _)
        | exact hxy.trans_eq (dist_comm _ _))
  have sB := Functional.separated_bondAt i (0 : Point 2)
  have cv := close_word (.inl ∘ l : Fin m → Base) v
  have cw := close_word (.inl ∘ k : Fin n → Base) w
  have hbP := close_separated (close_bond i) cv (by linarith : 0 + ‖v‖ < dist u x) sB hP'
  have hbQ := close_separated (close_bond i) cw (by linarith : 0 + ‖w‖ < dist u y) sB hQ'
  have hbPQ := Functional.separated_add.mpr ⟨hbP, (Functional.separated_shift y).mpr hQ',
    fun a' ha' => (Multiset.mem_add.mp ha').elim
      (close_apart (close_bond i) cw (by linarith : 0 + ‖w‖ < dist u y) a')
      (close_apart cv cw (by linarith : ‖v‖ + ‖w‖ < dist x y) a')⟩
  rw [bond_shift] at hbP hbQ hbPQ
  have r₀ := he.reading_tends hν hS hl ht hp (Functional.separated_bondAt i u)
  have r₁ := he.reading_tends hν hS hl ht hp hbP
  have r₂ := he.reading_tends hν hS hl ht hp hbQ
  have r₃ := he.reading_tends hν hS hl ht hp hbPQ
  have m₁ := (cluster_tends he hν hS hl l hv x).mono_left Nat.hyperfilter_le_atTop
  have m₂ := (cluster_tends he hν hS hl k hw y).mono_left Nat.hyperfilter_le_atTop
  have hlim := ((r₃.sub (m₁.mul r₂)).sub (m₂.mul r₁)).add ((m₁.mul m₂).mul r₀)
  have hZ (j : ℕ) : blocks X (fun q j => cell (mesh (r j)) (![u, x, y] q)) j = fun σ =>
      reading z (r j) (Functional.bondAt i u) σ *
        (reading z (r j) (Functional.shift x P) σ - ∫ τ, cluster z l v x (r j) τ ∂ν.toMeasure) *
        (reading z (r j) (Functional.shift y Q) σ - ∫ τ, cluster z k w y (r j) τ ∂ν.toMeasure) := by
    funext σ
    rw [blocks_apply, Finset.prod_apply, Fin.prod_univ_three, reading_bond]
    exact congrArg₂ (· * ·) (congrArg (_ * ·) (cluster_shift ν z l v x (r j) σ))
      (cluster_shift ν z k w y (r j) σ)
  have hv' := tendsto_nhds_unique (he.tends hν ht hT) (hlim.congr fun j => by
    have h := ratio_expand ν a b r h j (reading_bounded z (r j) (Functional.bondAt i u))
      (reading_bounded z (r j) (Functional.shift x P))
      (reading_bounded z (r j) (Functional.shift y Q))
      (∫ τ, cluster z l v x (r j) τ ∂ν.toMeasure) (∫ τ, cluster z k w y (r j) τ ∂ν.toMeasure)
    rw [← hZ j, ← reading_sum, ← reading_sum, ← reading_sum] at h
    exact h.symm)
  rw [hc i u, mul_zero, add_zero] at hv'
  rw [hv'] at hb
  refine hb.trans_eq ?_
  have hprod : (∏ q, (![D₀, D₁, D₂] : Fin 3 → ℝ) q * (160 / d) ^ (![2, g, g] : Fin 3 → ℝ) q) =
      D₀ * D₁ * D₂ * ((160 / d) ^ (2 : ℝ) * ((160 / d) ^ g * (160 / d) ^ g)) := by
    rw [Fin.prod_univ_three]
    change D₀ * (160 / d) ^ (2 : ℝ) * (D₁ * (160 / d) ^ g) * (D₂ * (160 / d) ^ g) = _
    ring
  rw [hprod, powers hd₀]
  ring

/-- Two centered even words. -/
theorem Extremal.two (he : Extremal ν a b η r h A) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hl : IsConformalScalingLimit ν S z μ F W K Δ) (ht : BoundedTwist)
    (hp : BoundedPrediction) (hG : Gains ν g C₀) (hg : 1 < g) (hC : 0 < C₀) :
    ∀ P Q : Functional.Word, Functional.Magnetic P → Functional.Magnetic Q →
      Functional.Separated P → Functional.Separated Q →
      Even (Multiset.card P) → Even (Multiset.card Q) → ∃ C d₀ : ℝ, 0 < C ∧ 1 ≤ d₀ ∧
      ∀ (x y : Point 2) (R d : ℝ), d₀ ≤ d → ‖x‖ ≤ R → ‖y‖ ≤ R → d ≤ dist x y →
        |functional ν z a b r h (Functional.shift x P + Functional.shift y Q) -
          means ν z P * functional ν z a b r h (Functional.shift y Q) -
          means ν z Q * functional ν z a b r h (Functional.shift x P)| ≤
            C * R ^ 2 * d ^ (-(2 * g)) := by
  intro P Q hP hQ hP' hQ' eP eQ
  obtain ⟨m, l, v, rfl⟩ := Functional.exists_word hP
  obtain ⟨n, k, w, rfl⟩ := Functional.exists_word hQ
  have hm : Even m := by simpa [Functional.word] using eP
  have hn : Even n := by simpa [Functional.word] using eQ
  have hv := (Functional.word_separated _ _).mp hP'
  have hw := (Functional.word_separated _ _).mp hQ'
  have hg₀ : 0 ≤ g := zero_le_one.trans hg.le
  obtain ⟨V, hV, hval⟩ := he.blocks_value hν ht 2
  obtain ⟨D₁, s, hD₁, hs, h₁⟩ := cluster_fades he hν hS hl ht hG hg₀ hC hm l hv
  obtain ⟨D₂, t, hD₂, ht', h₂⟩ := cluster_fades he hν hS hl ht hG hg₀ hC hn k hw
  refine ⟨V * (D₁ * D₂ * 160 ^ (0 + 2 * g)), 2 + 160 * s + 160 * t + ‖v‖ + ‖w‖,
    by positivity, by linarith [norm_nonneg v, norm_nonneg w], ?_⟩
  intro x y R d hd hx hy hxy
  have nv := norm_nonneg v
  have nw := norm_nonneg w
  have hd₀ : 0 < d := by linarith
  let P := Functional.word (.inl ∘ l) v
  let Q := Functional.word (.inl ∘ k) w
  let X : Fin 2 → ℕ → Observable :=
    ![fun j => centered ν (cluster z l v x (r j)), fun j => centered ν (cluster z k w y (r j))]
  obtain ⟨hT, hb⟩ := hval X ![g, g] ![D₁, D₂] ![s, t]
    (fun q => by fin_cases q; exacts [h₁ x, h₂ y])
    (fun q => by fin_cases q; exacts [hg₀, hg₀])
    (fun q => by fin_cases q; exacts [hD₁.le, hD₂.le]) ![x, y] R d (by linarith)
    (fun q => by
      fin_cases q
      · change 160 * s ≤ d
        linarith
      · change 160 * t ≤ d
        linarith) (extent_bound hx hy hxy)
    (fun q => by fin_cases q; exacts [hx, hy])
    (fun q q' hq => by
      fin_cases q <;> fin_cases q' <;> first
        | exact absurd rfl hq
        | exact hxy
        | exact hxy.trans_eq (dist_comm _ _))
  have cv := close_word (.inl ∘ l : Fin m → Base) v
  have cw := close_word (.inl ∘ k : Fin n → Base) w
  have hPQ := close_separated cv cw (by linarith : ‖v‖ + ‖w‖ < dist x y) hP' hQ'
  have r₁ := he.reading_tends hν hS hl ht hp ((Functional.separated_shift x).mpr hP')
  have r₂ := he.reading_tends hν hS hl ht hp ((Functional.separated_shift y).mpr hQ')
  have r₃ := he.reading_tends hν hS hl ht hp hPQ
  have m₁ := (cluster_tends he hν hS hl l hv x).mono_left Nat.hyperfilter_le_atTop
  have m₂ := (cluster_tends he hν hS hl k hw y).mono_left Nat.hyperfilter_le_atTop
  have hlim := (r₃.sub (m₁.mul r₂)).sub (m₂.mul r₁)
  have hZ (j : ℕ) : blocks X (fun q j => cell (mesh (r j)) (![x, y] q)) j = fun σ =>
      (1 : Observable) σ *
        (reading z (r j) (Functional.shift x P) σ - ∫ τ, cluster z l v x (r j) τ ∂ν.toMeasure) *
        (reading z (r j) (Functional.shift y Q) σ - ∫ τ, cluster z k w y (r j) τ ∂ν.toMeasure) := by
    funext σ
    rw [blocks_apply, Finset.prod_apply, Fin.prod_univ_two, Pi.one_apply, one_mul]
    exact congrArg₂ (· * ·) (cluster_shift ν z l v x (r j) σ) (cluster_shift ν z k w y (r j) σ)
  have hv' := tendsto_nhds_unique (he.tends hν ht hT) (hlim.congr fun j => by
    have h := ratio_expand ν a b r h j (B := 1) (.of_continuous continuous_const)
      (reading_bounded z (r j) (Functional.shift x P))
      (reading_bounded z (r j) (Functional.shift y Q))
      (∫ τ, cluster z l v x (r j) τ ∂ν.toMeasure) (∫ τ, cluster z k w y (r j) τ ∂ν.toMeasure)
    rw [← hZ j, one_mul, one_mul, ← reading_sum, ratio_one hν, mul_zero, add_zero] at h
    exact h.symm)
  rw [hv'] at hb
  refine hb.trans_eq ?_
  have hprod : (∏ q, (![D₁, D₂] : Fin 2 → ℝ) q * (160 / d) ^ (![g, g] : Fin 2 → ℝ) q) =
      D₁ * D₂ * ((160 / d) ^ (0 : ℝ) * ((160 / d) ^ g * (160 / d) ^ g)) := by
    rw [Fin.prod_univ_two, Real.rpow_zero]
    change D₁ * (160 / d) ^ g * (D₂ * (160 / d) ^ g) = _
    ring
  rw [hprod, powers hd₀, zero_add]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector
end
