module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Pair.Step

/-!
# Decay of differences in the position of one bond

The field for differences of any order of the source, for the limiting
functional of an extremal sequence. Long steps are compared with the plain
bound at each point.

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

private theorem ratio_total (ν : ProbabilityMeasure (SpinConfiguration 2)) (a b : ℕ) (r h : ℕ → ℕ)
    (j : ℕ) (s : Finset ℕ) (c : ℕ → ℝ) {Z : ℕ → Observable} (hZ : ∀ t, IsBoundedObservable (Z t)) :
    ratio ν a b r h (fun _ => ∑ t ∈ s, c t • Z t) j =
      ∑ t ∈ s, c t * ratio ν a b r h (fun _ => Z t) j := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h := ratio_smul ν a b r h (fun _ => 0) (fun _ => 0) j
    simpa using h
  | insert t s ht ih =>
    have hs : IsBoundedObservable (∑ t ∈ s, c t • Z t) := by
      clear ih ht
      induction s using Finset.induction_on with
      | empty => exact .of_continuous continuous_const
      | insert t s ht ih =>
        rw [Finset.sum_insert ht]
        exact ((hZ t).smul _).add ih
    have h₁ := ratio_add ν a b r h (Y := fun _ => c t • Z t) (Z := fun _ => ∑ t ∈ s, c t • Z t)
      (j := j) ((hZ t).smul _) hs
    have h₂ := ratio_smul ν a b r h (fun _ => c t) (fun _ => Z t) j
    simp only [Finset.sum_insert ht]
    rw [h₁, h₂, ih]

/-- The pairing of a difference converges to the difference of the functional. -/
theorem Extremal.difference_tends (he : Extremal ν a b η r h A) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hl : IsConformalScalingLimit ν S z μ F W K Δ) (ht : BoundedTwist)
    (hp : BoundedPrediction) (k : ℕ) (i : Fin 3) (u q : Point 2) {w : Functional.Word}
    (hw : ∀ t ≤ k, Functional.Separated (Functional.bondAt i (u + (t : ℝ) • q) + w)) :
    Tendsto (fun j => ratio ν a b r h (fun _ => shift (cell (mesh (r j)) u)
      ((step (cell (mesh (r j)) q))^[k] (slot z (r j) (.inr i))) * reading z (r j) w) j)
      (hyperfilter ℕ) (𝓝 ((-1) ^ k * Functional.difference k q
        (fun p => functional ν z a b r h (Functional.bondAt i p + w)) u)) := by
  have h₁ := tendsto_finsetSum (Finset.range (k + 1)) fun t ht' =>
    (he.step_tends hν hS hl ht hp i u q t (hw t (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht')))).const_mul
      ((-1 : ℝ) ^ k * ((-1) ^ t * k.choose t))
  have hlim : (-1 : ℝ) ^ k * Functional.difference k q
      (fun p => functional ν z a b r h (Functional.bondAt i p + w)) u =
      ∑ t ∈ Finset.range (k + 1), (-1 : ℝ) ^ k * ((-1) ^ t * k.choose t) *
        functional ν z a b r h (Functional.bondAt i (u + (t : ℝ) • q) + w) := by
    rw [Functional.difference, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by ring
  rw [hlim]
  refine h₁.congr fun j => ?_
  rw [step_sum, Finset.sum_mul]
  simp only [smul_mul_assoc]
  exact (ratio_total ν a b r h j _ _ fun t =>
    ((slot_bounded z (r j) (.inr i)).translate _).mul (reading_bounded z (r j) w)).symm

/-- A difference with short steps gains a power for each order. -/
theorem Extremal.bond_step (he : Extremal ν a b η r h A) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hl : IsConformalScalingLimit ν S z μ F W K Δ) (ht : BoundedTwist)
    (hp : BoundedPrediction) (hG : Gains ν g C₀) (hg : 0 ≤ g) (hC : 0 < C₀)
    (hc : ∀ i p, functional ν z a b r h (Functional.bondAt i p) = 0) (hm : Even m)
    (l : Fin m → Fin 2) {v : Config 2 m} (hv : Function.Injective v) (k : ℕ) :
    ∃ C c : ℝ, 0 < C ∧ 1 ≤ c ∧ ∀ (i : Fin 3) (u x q : Point 2) (R d : ℝ), c * max 1 ‖q‖ ≤ d →
      ‖u‖ ≤ R → ‖x‖ ≤ R → d ≤ dist u x → 2 * k * ‖q‖ ≤ d →
        |Functional.difference k q (fun p => functional ν z a b r h
          (Functional.bondAt i p + Functional.shift x (Functional.word (.inl ∘ l) v))) u| ≤
            C * R ^ 2 * (max 1 ‖q‖ / d) ^ k * d ^ (-(2 + g)) := by
  obtain ⟨V, hV, hval⟩ := he.blocks_value hν ht 2
  obtain ⟨D₀, c, hD₀, hc₁, h₀⟩ := bond_step_fades he hν ht hp z k
  obtain ⟨D₁, s, hD₁, hs, h₁⟩ := cluster_fades he hν hS hl ht hG hg hC hm l hv
  refine ⟨V * (D₀ * D₁ * 160 ^ (2 + k + g)), 160 * c + 160 * s + 2 * ‖v‖ + 3, by positivity,
    by linarith [norm_nonneg v], ?_⟩
  intro i u x q R d hd hu hx hux hq
  have nv := norm_nonneg v
  let H := max 1 ‖q‖
  have hH : 1 ≤ H := le_max_left _ _
  have hsH := le_mul_of_one_le_right hs hH
  have hvH := le_mul_of_one_le_right nv hH
  have hd' : 160 * (c * H) + 160 * (s * H) + 2 * (‖v‖ * H) + 3 * H ≤ d := by
    refine le_trans (le_of_eq ?_) hd
    ring
  have hcH : 0 ≤ c * H := by positivity
  have hd₀ : 0 < d := by linarith
  have hdR : d ≤ 2 * R := by
    have h := norm_sub_le u x
    rw [← dist_eq_norm] at h
    linarith
  let P := Functional.word (.inl ∘ l) v
  let X : Fin 2 → ℕ → Observable := ![fun j =>
    (step (cell (mesh (r j)) q))^[k] (slot z (r j) (.inr i)),
    fun j => centered ν (cluster z l v x (r j))]
  obtain ⟨hT, hb⟩ := hval X ![2 + k, g] ![D₀ * H ^ k, D₁] ![c * H, s]
    (fun t => by fin_cases t; exacts [h₀ i q, h₁ x])
    (fun t => by fin_cases t; exacts [by change (0 : ℝ) ≤ 2 + k; positivity, hg])
    (fun t => by fin_cases t; exacts [by change 0 ≤ D₀ * H ^ k; positivity, hD₁.le])
    ![u, x] R d (by linarith)
    (fun t => by
      fin_cases t
      · change 160 * (c * H) ≤ d
        linarith
      · change 160 * s ≤ d
        linarith) hdR
    (fun t => by fin_cases t; exacts [hu, hx])
    (fun t t' ht => by
      fin_cases t <;> fin_cases t' <;> first
        | exact absurd rfl ht
        | exact hux
        | exact hux.trans_eq (dist_comm _ _))
  have sB (p : Point 2) := Functional.separated_bondAt i p
  have hsep : ∀ t ≤ k, Functional.Separated
      (Functional.bondAt i (u + (t : ℝ) • q) + Functional.shift x P) := by
    intro t htk
    have h₂ : ‖(t : ℝ) • q‖ ≤ k * ‖q‖ := by
      rw [norm_smul, Real.norm_natCast]
      gcongr
    have h₃ := dist_triangle u (u + (t : ℝ) • q) x
    rw [dist_self_add_right] at h₃
    have h := close_separated (close_bond i) (close_word (.inl ∘ l : Fin m → Base) v)
      (by linarith : 0 + ‖v‖ < dist (u + (t : ℝ) • q) x) (sB 0)
      ((Functional.word_separated _ _).mpr hv)
    rwa [bond_shift] at h
  have t₁ := he.difference_tends hν hS hl ht hp k i u q hsep
  have t₀ := he.difference_tends hν hS hl ht hp k i u q (w := 0) fun t _ => by
    rw [add_zero]
    exact sB _
  have m₁ := (cluster_tends he hν hS hl l hv x).mono_left Nat.hyperfilter_le_atTop
  have hzero : Functional.difference k q
      (fun p => functional ν z a b r h (Functional.bondAt i p + 0)) u = 0 := by
    simp only [Functional.difference, add_zero, hc, mul_zero, Finset.sum_const_zero]
  have hlim := t₁.sub (m₁.mul t₀)
  rw [hzero, mul_zero, mul_zero, sub_zero] at hlim
  let B (j : ℕ) : Observable := shift (cell (mesh (r j)) u)
    ((step (cell (mesh (r j)) q))^[k] (slot z (r j) (.inr i)))
  have hB (j : ℕ) : IsBoundedObservable (B j) :=
    (step_bounded (slot_bounded z (r j) (.inr i)) _ k).translate _
  have hZ (j : ℕ) : blocks X (fun t j => cell (mesh (r j)) (![u, x] t)) j = fun σ =>
      (1 : Observable) σ * (B j σ - 0) *
        (reading z (r j) (Functional.shift x P) σ - ∫ τ, cluster z l v x (r j) τ ∂ν.toMeasure) := by
    funext σ
    rw [blocks_apply, Finset.prod_apply, Fin.prod_univ_two, Pi.one_apply, one_mul, sub_zero]
    exact congrArg (_ * ·) (cluster_shift ν z l v x (r j) σ)
  have hv' := tendsto_nhds_unique (he.tends hν ht hT) (hlim.congr fun j => by
    have h := ratio_expand ν a b r h j (B := 1) (.of_continuous continuous_const) (hB j)
      (reading_bounded z (r j) (Functional.shift x P)) 0
      (∫ τ, cluster z l v x (r j) τ ∂ν.toMeasure)
    rw [← hZ j, one_mul, zero_mul, zero_mul, zero_mul, sub_zero, add_zero] at h
    have hone : reading z (r j) 0 = 1 := rfl
    rw [hone, mul_one]
    exact h.symm)
  rw [hv', abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at hb
  refine hb.trans_eq ?_
  have h160 : 0 < 160 / d := by positivity
  have hprod : (∏ t, (![D₀ * H ^ k, D₁] : Fin 2 → ℝ) t * (160 / d) ^ (![2 + k, g] : Fin 2 → ℝ) t) =
      D₀ * H ^ k * D₁ * (160 / d) ^ (2 + k + g) := by
    rw [Fin.prod_univ_two, Real.rpow_add h160 (2 + k) g]
    change D₀ * H ^ k * (160 / d) ^ (2 + (k : ℝ)) * (D₁ * (160 / d) ^ g) = _
    ring
  have hpow : d ^ (-(2 + g)) = d ^ k * (d ^ (2 + k + g))⁻¹ := by
    rw [← Real.rpow_neg hd₀.le, ← Real.rpow_natCast, ← Real.rpow_add hd₀]
    congr 1
    ring
  rw [hprod, hpow, Real.div_rpow (by norm_num) hd₀.le, div_pow]
  field_simp
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector
end
