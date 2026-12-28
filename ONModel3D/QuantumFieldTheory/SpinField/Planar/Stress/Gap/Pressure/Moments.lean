module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Pressure.Separated
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Pressure.Collision
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Pressure.Window

/-!
# From separated words to real powers of a varying field

At fixed collision cutoff the coefficient mass of each magnetic
packet is bounded. The annular square estimate controls the discarded
tuples uniformly, so the limit holds for every fixed power.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Pressure

open Critical NonGaussian MeasureTheory Filter Scaling
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open scoped Topology InnerProductSpace ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B C D v : ℝ}
    {n : ℕ → ℕ} {m r : ℕ} {X : ℕ → Observable}


open Report (size regionAt tuples Covered)

structure QuietWeight (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (n : ℕ → ℕ) (v : ℝ) (X : ℕ → Observable) (C : ℝ) : Prop where
  bounded : ∀ j, IsBoundedObservable (X j)
  positive : 0 < C
  dominates : ∀ᶠ j in atTop, Dominated ν (size v (n j)) (X j) C
  separated : VanishingWords ν z n v X

namespace QuietWeight

variable {p : ℕ → (Fin m → Site) → ℝ} {f : Fin m → RealTest}

theorem far (w : QuietWeight ν z n v X C) (hn : Tendsto n atTop atTop)
    (l : Fin m → Fin 2) (r : ℕ)
    (hf : ∀ i, HasCompactSupport ⇑(f i)) (hf' : ∀ i x, 0 ≤ f i x)
    (hp : Covered 128 v n f p) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ k in atTop, let b := mesh (n k)
      |pairing ν (X k) (polynomial z b l (tuples m (regionAt 128 v (n k)))
        (fun y => p k y * pairMask m r (position b ∘ y)))| ≤ d := by
  have ha : Vanishing (mesh ∘ n) := mesh_vanishing.comp hn
  obtain ⟨B,hB,hb⟩ := Report.weight_bound ha hf hf'
  filter_upwards [hp, w.separated m l r _ (div_pos hd hB)] with k hc hs b
  let Y := tuples m (regionAt 128 v (n k))
  let q := fun y => p k y * pairMask m r (position b ∘ y)
  rw [Report.pairing_polynomial ν (w.bounded k)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hbound : (∑ y ∈ Y, |q y|) ≤ B := by
    refine le_trans (Finset.sum_le_sum fun y h => ?_) (hb k Y)
    have hh := pairMask_mem_Icc m r (position b ∘ y)
    dsimp only [q]
    rw [abs_mul, abs_of_nonneg hh.1]
    exact (mul_le_of_le_one_right (abs_nonneg _) hh.2).trans (hc y h)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right hbound (div_pos hd hB).le).trans_eq
    (mul_div_cancel₀ _ hB.ne'))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun y h => ?_
  rw [abs_mul]
  by_cases hz : pairMask m r (position b ∘ y) = 0
  · simp only [q,hz,mul_zero,abs_zero,zero_mul,le_refl]
  exact mul_le_mul_of_nonneg_left (hs y (fun i => Fintype.mem_piFinset.mp h i) hz) (abs_nonneg _)

theorem polynomial_zero (w : QuietWeight ν z n v X C)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hn : Tendsto n atTop atTop)
    (l : Fin m → Fin 2) (hf : ∀ i, HasCompactSupport ⇑(f i)) (hf' : ∀ i x, 0 ≤ f i x)
    (hp : Covered 128 v n f p) :
    Tendsto (fun k => pairing ν (X k) (polynomial z (mesh (n k)) l
      (tuples m (regionAt 128 v (n k))) (p k))) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun d hd => ?_
  obtain ⟨r,hr⟩ := (collision hν hS h hn w.positive w.dominates l hf hf' (half_pos hd)).exists
  filter_upwards [w.far hn l r hf hf' hp (half_pos hd),hr,hp] with k hs he hpk
  rw [Real.dist_eq, sub_zero, Report.pairing_split ν (w.bounded k) _ _ _ _ _
    (fun y => pairMask m r (position (mesh (n k)) ∘ y))]
  exact (abs_add_le _ _).trans_lt ((add_lt_add_of_le_of_lt hs (he (p k) hpk)).trans_eq
    (add_halves d))

theorem packet_zero (w : QuietWeight ν z n v X C)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hn : Tendsto n atTop atTop)
    (hv : 0 < v) (l : Fin m → Fin 2) {g : ℕ → Fin m → Site → ℝ} (hd : 0 ≤ D)
    (hg : ∀ᶠ k in atTop, ∀ i x, |g k i x| ≤ D) :
    Tendsto (fun k => pairing ν (X k) (packet z (mesh (n k)) l
      (fun _ => regionAt 128 v (n k)) (g k))) atTop (𝓝 0) := by
  obtain ⟨u,hu,hu',hmajor⟩ := Report.smooth_majorant (Report.extent 128 v) D hd
  simp_rw [packet_polynomial]
  refine w.polynomial_zero hν hS h hn l (f := fun _ => u)
    (fun _ => hu) (fun _ => hu') (p := fun k => packetCoeff (mesh (n k)) (g k)) ?_
  filter_upwards [hg, Report.region_bounds hn hv 128] with k hk hs y hy
  rw [packetCoeff_abs, packetCoeff, magneticWeight]
  exact mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ =>
      (hk i _).trans (hmajor _ (hs (y i) (Fintype.mem_piFinset.mp hy i)).2))
    (pow_nonneg (mesh (n k)).property.le _)

theorem powers (hX : QuietWeight ν z n v X C)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hn : Tendsto n atTop atTop)
    (hv : 0 < v) (hd : 0 < D) {w : ℕ → Site → ℝ}
    (hw : ∀ᶠ j in atTop, Profile ν D (4 * size v (n j)) (w j)) (r : ℕ) :
    Tendsto (fun j => pairing ν (X j)
      (fun σ => signal (4 * size v (n j)) (w j) σ ^ r)) atTop (𝓝 0) := by
  obtain ⟨B,hB,hb⟩ := profile_bound hν hS h hn hv hd
  refine (hX.packet_zero hν hS h hn hv (fun _ : Fin r => 0)
    (g := fun j _ => amplitude z (n j) (w j)) hB.le
    ((hb.and hw).mono fun j hj _ => hj.1 _ hj.2)).congr' ?_
  filter_upwards [hw] with j hj
  exact congrArg (pairing ν (X j)) (signal_power hj.2.1 z (n j) r).symm

end QuietWeight

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Pressure
end
