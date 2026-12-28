module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Signal.Quadratic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Signal.Collision
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Band

/-!
# Compact tests for the separated part of a report polynomial

A fixed collision cutoff restricts all contributing tuples to one
magnetic band, including the distinguished point at the origin.
A compact smooth majorant controls their total coefficient mass.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Report

open Critical NonGaussian MeasureTheory Filter Scaling
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology InnerProductSpace

variable {ν q : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B C D v : ℝ}
    {n : ℕ → ℕ} {m A r : ℕ} {X H : Observable}

open ContactGrid
open scoped ContDiff

theorem smooth_majorant (R D : ℝ) (hd : 0 ≤ D) :
    ∃ f : RealTest, HasCompactSupport ⇑f ∧ (∀ x, 0 ≤ f x) ∧ (∀ x, ‖x‖ ≤ R → D ≤ f x) := by
  let b : ContDiffBump (0 : Point 2) :=
    ⟨|R| + 1, |R| + 2, by positivity, by linarith⟩
  let g (x : Point 2) := D * b x
  have hg : HasCompactSupport g := b.hasCompactSupport.mul_left (f := fun _ => D)
  have hc : ContDiff ℝ ∞ g := contDiff_const.mul b.contDiff
  refine ⟨hg.toSchwartzMap hc, hg, fun x => mul_nonneg hd b.nonneg, fun x hx => ?_⟩
  change D ≤ D * b x
  have hm : x ∈ Metric.closedBall (0 : Point 2) b.rIn := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hx.trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
  rw [b.one_of_mem_closedBall hm, mul_one]

theorem weight_bound {a : ℕ → Spacing} (ha : Vanishing a) {g : Fin m → RealTest}
    (hg : ∀ i, HasCompactSupport ⇑(g i)) (hn : ∀ i x, 0 ≤ g i x) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, ∀ Y : Finset (Fin m → Site),
      (∑ x ∈ Y, (a k).val ^ (3 * m) * magneticWeight g (position (a k) ∘ x)) ≤ C := by
  obtain ⟨C, hC⟩ := (tendsto_sample ha (continuous_magneticWeight g)
    (compact_magneticWeight hg)).bddAbove_range
  refine ⟨max 1 C, zero_lt_one.trans_le (le_max_left _ _), fun k Y => ?_⟩
  have hs := summable_weight (a k) (compact_magneticWeight hg) (fun _ => 1)
  simp only [mul_one] at hs
  exact (hs.sum_le_tsum Y fun x _ => mul_nonneg (pow_nonneg (a k).property.le _)
    (magneticWeight_nonneg hn _)).trans ((hC (Set.mem_range_self k)).trans (le_max_right _ _))

theorem compact_band {L : Set (Config 2 m)} (hl : IsCompact L)
    (hi : ∀ y ∈ L, Function.Injective (withCenter y)) :
    ∀ᶠ J : ℕ in atTop, L ⊆ band m J := by
  by_contra! hf
  have he (k : ℕ) : ∃ y ∈ L, y ∉ band m k := by
    obtain ⟨j, hj, hj'⟩ := (hf.and_eventually (eventually_ge_atTop k)).exists
    obtain ⟨y, hy, hy'⟩ := Set.not_subset.mp hj
    exact ⟨y, hy, fun h => hy' (band_mono hj' h)⟩
  choose x hx hx' using he
  obtain ⟨y, hy, φ, hφ, hxy⟩ := hl.tendsto_subseq hx
  obtain ⟨J, hJ⟩ := (eventually_band hxy (hi y hy)).exists
  obtain ⟨j, hj, hj'⟩ := (hJ.and (hφ.tendsto_atTop.eventually (eventually_ge_atTop J))).exists
  exact hx' (φ j) (band_mono hj' hj)

theorem mask_band (m r : ℕ) (hv : 0 < v) (R : ℝ) :
    ∀ᶠ J : ℕ in atTop, ∀ y : Config 2 m, (∀ i, v ≤ ‖y i‖ ∧ ‖y i‖ ≤ R) →
      pairMask m r y ≠ 0 → y ∈ band m J := by
  let L : Set (Config 2 m) :=
    (Metric.closedBall 0 |R| ∩ {y | ∀ i, v ≤ ‖y i‖}) ∩ tsupport (pairMask m r)
  have hc : IsClosed {y : Config 2 m | ∀ i, v ≤ ‖y i‖} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i).norm
  have hL : IsCompact L := ((isCompact_closedBall _ _).inter_right hc).inter_right
    (isClosed_tsupport _)
  have hi (y) (hy : y ∈ L) : Function.Injective (withCenter y) := by
    refine Fin.cons_injective_iff.mpr ⟨?_, pairMask_injective m r _ hy.2⟩
    rintro ⟨i, he⟩
    exact (norm_pos_iff.mp (hv.trans_le (hy.1.2 i))) he
  filter_upwards [compact_band hL hi] with J hj y hy hp
  apply hj
  refine ⟨⟨?_, fun i => (hy i).1⟩, subset_tsupport _ hp⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (pi_norm_le_iff_of_nonneg (abs_nonneg R)).mpr fun i => (hy i).2.trans (le_abs_self _)

theorem separated_quiet {V : PointSource n}
    (h : V.Invisible ν (magneticTests z))
    (hn : Tendsto n atTop atTop) (hv : 0 < v) (A : ℕ) (l : Fin m → Fin 2)
    (r : ℕ) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ k in atTop, ∀ x : Fin m → Site, (∀ i, x i ∈ regionAt A v (n k)) →
      pairMask m r (position (mesh (n k)) ∘ x) ≠ 0 →
      |pairing ν (V.X k) (spinWord z (mesh (n k)) l x)| ≤ d := by
  obtain ⟨J, hJ, hJ', hh⟩ := ((eventually_ge_atTop 1).and
    ((eventually_ge_atTop m).and (mask_band m r hv (extent A v)))).exists
  filter_upwards [h J d hd, region_bounds hn hv A] with k hk he x hx hne
  have hm := Nat.le_mul_of_pos_left (n k) hJ
  exact hk _ le_rfl _ hm hm _ ⟨m, hJ', l, x,
    hh _ (fun i => ⟨(he _ (hx i)).1.le, (he _ (hx i)).2⟩) hne, rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Report
end
