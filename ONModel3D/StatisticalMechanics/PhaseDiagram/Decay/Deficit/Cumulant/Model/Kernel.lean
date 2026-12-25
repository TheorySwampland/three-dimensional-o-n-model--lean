module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source.Local
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Model.Reading

/-! The smoothing weights as averages of readings, and the separated estimate for a reading and
functions on the two sides of it, (P5) and (P6) of
research/phase-diagram/work/deficit-merge.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Model

open Finset MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)
open Source (Cancels moved Steep)

variable {N : ℕ+}

/-- The point mass at zero minus the weight. -/
def defect (θ : Site →₀ ℝ) (z : Site) : ℝ := (if z = 0 then 1 else 0) - θ z

/-- Smoothing weights of order `K` in the cube of radius `s`. -/
structure IsKernel (K s : ℕ) (θ : Site →₀ ℝ) : Prop where
  support : ∀ z ∈ θ.support, ∀ c, |z c| ≤ (s:ℤ)
  mass : ∑ z ∈ θ.support, |θ z| ≤ 8 * (K:ℝ) ^ 3
  sup : ∀ z, |θ z| ≤ 64 * (K:ℝ) ^ 9 / (s:ℝ) ^ 3
  cancel : Cancels s K (1 + 8 * (K:ℝ) ^ 3) (defect θ)

theorem mem_box {s : ℕ} {z : Site} : z ∈ Table.Smooth.box s ↔ ∀ c, |z c| ≤ (s:ℤ) := by
  simp [Table.Smooth.box, abs_le]

/-- Keep the one-step variation of the same averaging weights for the high rows. -/
theorem exists_smooth_kernel {K s : ℕ} (hK : 1 ≤ K) (hs : 2 * K ^ 2 ≤ s) :
    ∃ θ : Site →₀ ℝ, IsKernel K s θ ∧ Table.Smooth.IsSmoothing K s θ := by
  obtain ⟨ω, h⟩ := Table.Smooth.smoothing hK hs
  have hb (z : Site) (hz : ω z ≠ 0) : z ∈ Table.Smooth.box s :=
    mem_box.2 fun c => (h.support z hz c).2
  refine ⟨Finsupp.onFinset (Table.Smooth.box s) ω hb, ⟨fun z hz => mem_box.1 (hb z ?_), h.mass _,
    h.sup, ?_, fun P hP => ?_⟩, h⟩
  · simpa using hz
  · refine (sum_le_sum fun z _ => abs_sub _ _).trans ?_
    rw [sum_add_distrib]
    refine add_le_add (le_of_eq ?_) (h.mass _)
    rw [sum_eq_single_of_mem 0 (mem_box.2 fun c => by simp) fun z _ hz => by simp [hz]]
    simp
  · simp only [defect, sub_mul, sum_sub_distrib, Finsupp.onFinset_apply]
    rw [h.moment P hP, sum_eq_single_of_mem 0 (mem_box.2 fun c => by simp)
      fun z _ hz => by simp [hz]]
    simp only [ite_true, one_mul, Pi.zero_apply, Int.cast_zero]
    exact sub_self _

theorem exists_kernel {K s : ℕ} (hK : 1 ≤ K) (hs : 2 * K ^ 2 ≤ s) :
    ∃ θ : Site →₀ ℝ, IsKernel K s θ :=
  (exists_smooth_kernel hK hs).imp fun _ h => h.1

/-- The defect of an average as a combination of shifts. -/
theorem sub_avg {s : ℕ} {θ : Site →₀ ℝ} (h : ∀ z ∈ θ.support, ∀ c, |z c| ≤ (s:ℤ))
    (F : SpinConfiguration N → ℝ) (σ : SpinConfiguration N) :
    F σ - avg move θ F σ = moved s (defect θ) F σ := by
  rw [Source.moved_apply]
  simp only [defect, sub_mul, sum_sub_distrib]
  rw [sum_eq_single_of_mem 0 (mem_box.2 fun c => by simp) fun z _ hz => by simp [hz]]
  congr 1
  · rw [ite_eq_left rfl, one_mul]
    exact congrArg F (funext fun x => congrArg σ (add_zero x).symm)
  · exact Finset.sum_subset (fun z hz => mem_box.2 (h z hz)) fun z _ hz => by
      rw [Finsupp.notMem_support_iff.1 hz, zero_mul]

theorem dependsOn_of_measurable {A : Set Site} {F : SpinConfiguration N → ℝ}
    (h : Measurable[sites A] F) : DependsOn F A := fun _ _ k =>
  Measurable.factorsThrough h (funext fun x : A => k x.1 x.2)

theorem ht_ball (n : Normal) {x y : Site} {r : ℕ} (h : x ∈ ball y r) :
    n.ht y - 2 * r ≤ n.ht x ∧ n.ht x ≤ n.ht y + 2 * r := by
  have h1 : dist (x - y) 0 ≤ (r:ℝ) := by
    rw [dist_zero_right, pi_norm_le_iff_of_nonneg (Nat.cast_nonneg r)]
    intro c
    rw [Int.norm_eq_abs]
    exact_mod_cast h c
  have h2 : |((n.ht (x - y) : ℤ) : ℝ)| ≤ 2 * r := (n.bound _).trans (by linarith)
  have h3 : |n.ht (x - y)| ≤ 2 * (r:ℤ) := by exact_mod_cast h2
  rw [map_sub] at h3
  have := abs_le.1 h3
  constructor <;> omega

variable {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- The defect of an average is nearly uncorrelated to functions on both sides. -/
theorem separate_sides (hr : IsReflectionPositiveState ν.toMeasure) {n : Normal} (hn : Steep ν n)
    {K s r g : ℕ} {θ : Site →₀ ℝ} (hθ : IsKernel K s θ) (hK : 0 < K) (hg : 0 < g) {y : Site}
    {F : SpinConfiguration N → ℝ} {A : ℝ} (hF : Measurable[sites (ball y r)] F)
    (hA : ∀ σ, |F σ| ≤ A) {κ : Type} [DecidableEq κ] {C : Finset κ}
    {G : κ → SpinConfiguration N → ℝ} {B : κ → ℝ} {P : κ → Set Site}
    (hG : ∀ k ∈ C, Measurable[sites (P k)] (G k)) (hB : ∀ k ∈ C, ∀ σ, |G k σ| ≤ B k)
    (hP : ∀ k ∈ C, (∀ x ∈ P k, n.ht x ≤ n.ht y - 2 * r - g) ∨
      ∀ x ∈ P k, n.ht y + 2 * r + g ≤ n.ht x) :
    |∫ σ, (F σ - avg move θ F σ) * ∏ k ∈ C, G k σ ∂ν.toMeasure| ≤
      (1 + 8 * (K:ℝ) ^ 3) * (Source.gain * s / g) ^ K * (A * ∏ k ∈ C, B k) := by
  classical
  let p (k : κ) : Prop := ∀ x ∈ P k, n.ht x ≤ n.ht y - 2 * r - g
  have meas (D : Finset κ) (hD : D ⊆ C) : Measurable fun σ => ∏ k ∈ D, G k σ :=
    Finset.measurable_fun_prod _ fun k hk => (hG k (hD hk)).mono (sites_le _) le_rfl
  have dep (D : Finset κ) (hD : D ⊆ C) (U : Set Site) (h : ∀ k ∈ D, P k ⊆ U) :
      DependsOn (fun σ => ∏ k ∈ D, G k σ) U := fun σ σ' e =>
    prod_congr rfl fun k hk => dependsOn_of_measurable (hG k (hD hk)) fun x hx => e x (h k hk hx)
  have bd (D : Finset κ) (hD : D ⊆ C) (σ : SpinConfiguration N) :
      |∏ k ∈ D, G k σ| ≤ ∏ k ∈ D, B k := by
    rw [abs_prod]
    exact prod_le_prod₀ (fun _ _ => abs_nonneg _) fun k hk => hB k (hD hk) σ
  have h := Source.separated (g := g) hr hn (a := n.ht y - 2 * r) (b := n.ht y + 2 * r) (by omega)
    (hF.mono (sites_le _) le_rfl)
    (fun σ σ' e => dependsOn_of_measurable hF fun x hx => e x (ht_ball n hx)) hA
    (meas _ (filter_subset p C)) (dep _ (filter_subset p C) _ fun k hk => (mem_filter.1 hk).2)
    (bd _ (filter_subset p C)) (meas _ (filter_subset (fun k => ¬ p k) C))
    (dep _ (filter_subset (fun k => ¬ p k) C) _ fun k hk =>
      ((hP k (mem_filter.1 hk).1).resolve_left (mem_filter.1 hk).2))
    (bd _ (filter_subset (fun k => ¬ p k) C)) hθ.cancel hK hg
  rw [prod_filter_mul_prod_filter_not] at h
  refine le_of_eq_of_le (congrArg _ (integral_congr_ae (.of_forall fun σ => ?_))) h
  beta_reduce
  rw [sub_avg hθ.support, ← prod_filter_mul_prod_filter_not C p]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Model
end
