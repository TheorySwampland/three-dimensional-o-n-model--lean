module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Magnetic
import NonzeroQFT.AngularVolume

/-! For a pure spin word the total mass is known from the full magnetic
limit. On distinct positions the same mass is recovered by Riemann sums.
The difference controls the entire shrinking coincidence region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open scoped Topology InnerProductSpace ContDiff

open Critical.Interaction (Kernel)
open QFTInfra.Field.CorrelationFunction
open ConstructiveQFT.Model.Ising3D.ScalingLimit (ae_injective_config)

namespace ContactGrid

variable {n : ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {J : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ} {a : ℕ → Spacing}
    {D : Calibration} {G : ScalarStressKernel 2 (Fin 2)}
    {f : Fin n → RealTest} {b : Spacing}

theorem word_spin (ν : ProbabilityMeasure (SpinConfiguration 2)) (Δ B : ℝ)
    (z : Spacing → Spacing) (D : Calibration) (b : Spacing) (k : ℕ)
    (l : Fin n → Fin 2) (x : Fin n → Site) :
    word ν Δ B z D b k (Slot.spin ∘ l) x = spinKernel ν z b l x := by
  simp only [word, Function.comp_apply, reading, QFTInfra.Lattice.MaximalCorrelation.translate,
    add_zero, spinKernel, spinWord]

theorem pairMask_injective (n r : ℕ) :
    ∀ y ∈ tsupport (pairMask n r), Function.Injective y := by
  cases n with
  | zero => exact fun _ _ => Function.injective_of_subsingleton _
  | succ n => exact (collisionMask_cuts n r).2

theorem spinGrid_sub (ν : ProbabilityMeasure (SpinConfiguration 2))
    (z : Spacing → Spacing) (b : Spacing) (l : Fin n → Fin 2)
    (hf : ∀ i, HasCompactSupport ⇑(f i)) (m u : Config 2 n → ℝ) :
    spinGrid ν z b l f (fun y => m y - u y) =
      spinGrid ν z b l f m - spinGrid ν z b l f u := by
  have hs (w : Config 2 n → ℝ) :=
    summable_weight b ((compact_magneticWeight hf).mul_left (f := w)) (spinKernel ν z b l)
  simp only [Pi.mul_apply] at hs
  simp only [spinGrid, gridSum]
  rw [← (hs m).tsum_sub (hs u)]
  simp only [sub_mul, mul_sub]

theorem tendsto_pairMask_integral {F : Config 2 n → ℝ} (hF : Integrable F) :
    Tendsto (fun r => ∫ y, pairMask n r y * F y) atTop (𝓝 (∫ y, F y)) := by
  refine tendsto_integral_of_dominated_convergence (fun y => ‖F y‖)
    (fun r => (pairMask_smooth n r).continuous.aestronglyMeasurable.mul
      hF.aestronglyMeasurable) hF.norm ?_ ?_
  · intro r
    filter_upwards with y
    rw [norm_mul, Real.norm_of_nonneg (pairMask_mem_Icc n r y).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (pairMask_mem_Icc n r y).2
  · filter_upwards [ae_injective_config n] with y hy
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [pairMask_eventually_one hy] with r hr
    rw [hr, one_mul]

theorem tendsto_spinGrid_cut (h : Separated ν Δ B z D (correlations G) a)
    (hk : ∀ n (l : Fin n → Fin 2) (y : Config 2 n), Function.Injective y →
      G n (.inl ∘ l) y = K n l y)
    (hs : ∀ l, ContinuousOn (K n l) {y | Function.Injective y})
    (ha : Vanishing a) (l : Fin n → Fin 2) (hf : ∀ i, HasCompactSupport ⇑(f i)) (r : ℕ) :
    Tendsto (fun k => spinGrid ν z (a k) l f (pairMask n r)) atTop
      (𝓝 (∫ y, pairMask n r y * (K n l y * magneticWeight f y))) := by
  let u := fun y => pairMask n r y * magneticWeight f y
  have hc : Continuous u := (pairMask_smooth n r).continuous.mul (continuous_magneticWeight f)
  have hu : HasCompactSupport u := (compact_magneticWeight hf).mul_left (f := pairMask n r)
  have hi : ∀ y ∈ tsupport u, Function.Injective y :=
    fun y hy => pairMask_injective n r y (tsupport_mul_subset_left hy)
  have he (y) : pairMask n r y * (K n l y * magneticWeight f y) = u y * K n l y := by
    unfold u
    ring
  simp_rw [he]
  refine tendsto_gridSum ha hc hu hi (hs l) ?_
  intro δ hδ
  have hw : ∀ i, Allowed D a ((Slot.spin ∘ l) i) := fun _ => trivial
  filter_upwards [h _ _ hw [] _ hu hi δ hδ] with k hlim x hx
  have hc' : (∏ i, coefficient D ((Slot.spin ∘ l) i)) = 1 := by simp [coefficient]
  have h' := hlim x hx
  simp only [differences, derivatives, List.foldr_nil, correlations, hc', one_mul,
    word_spin] at h'
  rw [← hk n l _ (hi _ hx)]
  exact h'

/-- The pure magnetic weight carried by shrinking neighborhoods of *any*
pairwise coincidence tends to zero, with the original mesh limit first.
No convergence rate or separation of the original windows is required. -/
theorem magnetic_band (hS : IsRawField S) (h : IsConformalScalingLimit ν S z μ M J K Δ)
    (hsep : Separated ν Δ B z D (correlations G) a)
    (hk : ∀ n (l : Fin n → Fin 2) (y : Config 2 n), Function.Injective y →
      G n (.inl ∘ l) y = K n l y)
    (ha : Vanishing a) (l : Fin n → Fin 2) (hf : ∀ i, HasCompactSupport ⇑(f i)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ r in atTop, ∀ᶠ k in atTop,
      |spinGrid ν z (a k) l f (fun y => 1 - pairMask n r y)| < ε := by
  intro ε hε
  let F (y : Config 2 n) := K n l y * magneticWeight f y
  have hi : Integrable F := (h.moments n l f hf).1
  have ht := tendsto_pairMask_integral hi
  have hs : ∀ l, ContinuousOn (K n l) {y | Function.Injective y} :=
    fun l => (h.separated n l).1.continuousOn
  filter_upwards [Metric.tendsto_nhds.mp ht ε hε] with r hr
  rw [dist_comm, Real.dist_eq] at hr
  have hu := (tendsto_spinGrid hS h ha l hf).sub
    (tendsto_spinGrid_cut hsep hk hs ha l hf r)
  filter_upwards [hu.abs.eventually_lt_const hr] with k hk'
  rw [spinGrid_sub ν z _ l hf (fun _ => 1)]
  exact hk'

end ContactGrid

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
