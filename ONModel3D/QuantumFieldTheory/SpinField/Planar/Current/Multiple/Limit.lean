module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Multiple.Rows

/-!
# The common limit of all widths

All widths tend to zero independently. The convergence is uniform in
the positions on a compact set and in all unit directions, and holds for
every fixed list of position derivatives.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Multiple

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Stress Stress.Geometry Stress.Insertion Stress.Insertion.Radial
open Scaling NonGaussian MeasureTheory QFTInfra.Field.CorrelationFunction
open scoped RealInnerProductSpace
open Metric Function Filter
open Current.SpinOne (spinState spinState_bound)
open Stress.Multiple.Difference (Rows width width_pos width_le)
open scoped ContDiff Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S₀ : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ}
    {B a ρ : ℝ} {C S : Type} [Fintype C] [Fintype S] [DecidableEq C]

/-- Positive widths tending to zero independently. -/
def small (C : Type) : Filter (C → ℝ) := 𝓝[Set.pi Set.univ fun _ : C => Set.Ioi (0:ℝ)] 0

omit [DecidableEq C] in
theorem small_iff {P : (C → ℝ) → Prop} :
    (∀ᶠ w in small C, P w) ↔ ∃ ρ > 0, ∀ w : C → ℝ, (∀ c, 0 < w c ∧ w c < ρ) → P w := by
  rw [small, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine exists_congr fun ρ => and_congr_right fun hρ => forall_congr' fun w => ?_
  have hd (hw : ∀ c, 0 < w c) : dist w 0 < ρ ↔ ∀ c, w c < ρ := by
    rw [dist_zero_right, pi_norm_lt_iff hρ]
    exact forall_congr' fun c => by rw [Real.norm_of_nonneg (hw c).le]
  constructor
  · intro h hw
    exact h ((hd fun c => (hw c).1).mpr fun c => (hw c).2) fun c _ => (hw c).1
  · intro h hw hw'
    have hp : ∀ c, 0 < w c := fun c => hw' c (Set.mem_univ c)
    exact h fun c => ⟨hp c, (hd hp).mp hw c⟩

omit [DecidableEq C] in
theorem small_tendsto {α : Type*} {p : Filter α} {w : α → C → ℝ}
    (h : ∀ c, Tendsto (fun j => w j c) p (𝓝[>] 0)) : Tendsto w p (small C) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_pi_nhds.mpr
    fun c => (tendsto_nhdsWithin_iff.mp (h c)).1, ?_⟩
  have he : ∀ᶠ j in p, ∀ c, w j c ∈ Set.Ioi 0 :=
    eventually_all.mpr fun c => (tendsto_nhdsWithin_iff.mp (h c)).2
  exact he.mono fun j hj c _ => hj c

omit [DecidableEq C] in
instance small_neBot : (small C).NeBot :=
  (small_tendsto (p := 𝓝[>] (0:ℝ)) (w := fun r _ => r) fun _ => tendsto_id).neBot

/-- A width can be sent to zero before the others. -/
theorem small_iterated {f g : (C → ℝ) → ℝ} {b : ℝ} (i : C) (hf : Tendsto f (small C) (𝓝 b))
    (hg : ∀ᶠ w in small C, Tendsto (fun t => f (update w i t)) (𝓝[>] 0) (𝓝 (g w))) :
    Tendsto g (small C) (𝓝 b) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨ρ, hρ, h⟩ := small_iff.mp (Metric.tendsto_nhds.mp hf (ε/2) (half_pos hε))
  filter_upwards [hg, small_iff.mpr ⟨ρ, hρ, fun w hw => hw⟩] with w hw hw'
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  refine le_of_tendsto (hw.dist tendsto_const_nhds) ?_
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hρ)] with t ht ht'
  refine (h _ fun c => ?_).le
  by_cases hc : c = i
  · subst c
    rw [update_self]
    exact ⟨ht, ht'⟩
  · rw [update_of_ne hc]
    exact hw' c

/-- A fixed derivative as a function of the widths and of all parameters. -/
def reading (A : Set (C ⊕ S → Point 2)) (K : Kernel 2) (Δ B : ℝ) (l : S → Fin 2)
    (L : List (C ⊕ S → Point 2)) (w : C → ℝ) (p : A × Directions C) : ℝ :=
  along L (packed K Δ B p.2.val w l) p.1.val

theorem rows (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S₀)
    (h : IsConformalScalingLimit ν S₀ z μ M W K Δ) (B : ℝ) (l : S → Fin 2)
    (L : List (C ⊕ S → Point 2)) {A : Set (C ⊕ S → Point 2)} (hA : IsCompact A)
    (hi : ∀ x ∈ A, Injective x) :
    ∃ (a D : ℝ) (d : ℕ), Rows (reading A K Δ B l L) K Δ a (fun _ => 2) D d := by
  obtain ⟨a, R, ha, ha', _, hx⟩ := compact_apart hA hi
  obtain ⟨E, hE⟩ := spinState_bound hν hS h B
  choose D hD d hd using fun i : C => vector_bound (R := R) hν hS h ha ha' B l i L
  let T := fun i => D i * 8 ^ d i * |E|
  have hT (i) : 0 ≤ T i := mul_nonneg (mul_nonneg (hD i) (by positivity)) (abs_nonneg _)
  refine ⟨a, ∑ i, T i, ∑ i, d i, ha, Finset.sum_nonneg fun i _ => hT i, fun _ => zero_le_two, ?_⟩
  intro i w N hw p
  have hq : 0 < (8*a)⁻¹ := by positivity
  have hq₂ : (8*a)⁻¹ * (2*a) = 1/4 := by field_simp; norm_num
  have hwN := width_pos ha N
  have hwN' : width a N ≤ a := by simpa [width] using width_le ha.le (Nat.zero_le N)
  obtain ⟨hs, hn⟩ := hd i (width a N) hwN hwN' p.2 w hw p.1.val
    (hx _ p.1.2).1 (hx _ p.1.2).2
  refine ⟨fun t => spinState (magneticExtension K) Δ B ((8*a)⁻¹ * t) (p.2.val i),
    innerSL ℝ (along L (exteriorVector K Δ B (8*a)⁻¹ p.2.val w l i) p.1.val),
    spinState_propagates hν hS h B hq (by positivity) (by rw [hq₂]; norm_num) (p.2.2 i), ?_,
    fun t ht ht' => ?_⟩
  · rw [innerSL_apply_norm]
    beta_reduce
    rw [hq₂]
    have hEb := (hE (1/4) (by norm_num) le_rfl _ (p.2.2 i)).trans (le_abs_self E)
    have hu : (width a N/(8*a))⁻¹ = 8 * 2^N := by
      rw [width, div_div, inv_div]
      field_simp
    rw [hu] at hn
    refine (mul_le_mul hn hEb (norm_nonneg _) (by have := hD i; positivity)).trans ?_
    have hp : ((2:ℝ)^N) ^ d i ≤ 2 ^ (N * ∑ j, d j) := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_left N
        (Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ i)))
    calc
      _ = T i * ((2:ℝ)^N) ^ d i := by simp only [T]; rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul (Finset.single_le_sum (fun j _ => hT j) (Finset.mem_univ i)) hp
        (by positivity) (Finset.sum_nonneg fun j _ => hT j)
  · have ht₂ : (8*a)⁻¹ * t < 1 := by
      refine (mul_le_mul_of_nonneg_left ht' hq.le).trans_lt ?_
      rw [hq₂]
      norm_num
    exact packed_along hν hS h hq ht ht₂ B p.2.val w l i (p.2.2 i) L hs

/-- The limit of a fixed derivative. -/
def limitOf (K : Kernel 2) (Δ B : ℝ) (l : S → Fin 2) (L : List (C ⊕ S → Point 2))
    (v : C → Point 2) (x : C ⊕ S → Point 2) : ℝ :=
  limUnder (small C) fun w => along L (packed K Δ B v w l) x

/-- Uniform convergence for every fixed derivative and all directions. -/
theorem limitOf_uniform (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S₀)
    (h : IsConformalScalingLimit ν S₀ z μ M W K Δ) (ht : Current.BoundedTwist) (B : ℝ)
    (l : S → Fin 2) (L : List (C ⊕ S → Point 2)) {A : Set (C ⊕ S → Point 2)}
    (hA : IsCompact A) (hi : ∀ x ∈ A, Injective x) :
    TendstoUniformlyOn (fun w (p : (C ⊕ S → Point 2) × (C → Point 2)) =>
        along L (packed K Δ B p.2 w l) p.1)
      (fun p => limitOf K Δ B l L p.2 p.1) (small C) (A ×ˢ {v | ∀ c, radius (v c) = 1}) := by
  obtain ⟨a, D, d, hr⟩ := rows hν hS h B l L hA hi
  obtain ⟨g, hg⟩ := hr.uniform hν hS h ht
  have he (p : A × Directions C) : limitOf K Δ B l L p.2.val p.1.val = g p :=
    (hg.tendsto_at p).limUnder_eq
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformly_iff.mp hg ε hε] with w hw p hp
  have h₁ := hw (⟨p.1, hp.1⟩, ⟨p.2, hp.2⟩)
  rw [← he] at h₁
  exact h₁

theorem limitOf_tendsto (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S₀)
    (h : IsConformalScalingLimit ν S₀ z μ M W K Δ) (ht : Current.BoundedTwist) (B : ℝ)
    (l : S → Fin 2) (L : List (C ⊕ S → Point 2)) {v : C → Point 2}
    (hv : ∀ c, radius (v c) = 1) {x : C ⊕ S → Point 2} (hx : Injective x) :
    Tendsto (fun w => along L (packed K Δ B v w l) x) (small C) (𝓝 (limitOf K Δ B l L v x)) :=
  (limitOf_uniform hν hS h ht B l L isCompact_singleton (by simpa using hx)).tendsto_at
    (x := (x, v)) ⟨rfl, hv⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Multiple
end
