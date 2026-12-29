module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Compact.Face

/-!
# Point splitting of the stress tensor in a joint limit

Six magnetic pairs of vanishing width recover the fixed local tensor
against all other insertions, uniformly on compact sets of distinct
points and with every position derivative. A failure would give a
sequence of widths and points. A diagonal choice of the spacing turns it
into six lattice pairs of vanishing physical size.
-/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Compact

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open QFTInfra.Field.CorrelationFunction
open Stress (position offset faceDirection)
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Shell.Visitor (width width_tendsto spread_tendsto)
open Joint.Limit (Legs TameLabels ends ends_eventually negligible_rescale)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Critical.Interaction.Kernel 2} {Δ B : ℝ}
    {Q : ScalarStressKernel 2 (Fin 2)} {E : Stress.Insertion} {D : Calibration}
    {u : Part → ℝ} {a : ℕ → Spacing} {G : Mixed} {T : Stress.Tensor} {n : ℕ}

/-- The number of lattice steps along one leg of a face diagonal. -/
private noncomputable def steps (t : ℕ → ℝ) (a : ℕ → Spacing) (j k : ℕ) : ℕ+ :=
  width (t j / Real.sqrt 2) (a k)

/-- What is asked of the spacing number k at the width number j. -/
private structure Fine (Δ : ℝ) (z : Spacing → Spacing) (t : ℕ → ℝ) (a : ℕ → Spacing)
    (j k : ℕ) : Prop where
  ratio : dist (faceRatio Δ z (t j) (a k) (steps t a j k)) 1 < 1 / ((j : ℝ) + 1)
  long : j ≤ (steps t a j k).val
  short : (a k).val * (steps t a j k).val < t j / Real.sqrt 2 + 1 / ((j : ℝ) + 1)

private theorem fine_eventually (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ha : Vanishing a) {t : ℕ → ℝ} (j : ℕ)
    (ht : 0 < t j) : ∀ᶠ k in atTop, Fine Δ z t a j k := by
  have he : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
  have hw : 0 < t j / Real.sqrt 2 := by positivity
  filter_upwards [Metric.tendsto_nhds.mp (faceRatio_tendsto hν hS h ha ht) _ he,
    (tendsto_PNat_val_atTop_atTop.comp (width_tendsto ha hw)).eventually_ge_atTop j,
    (spread_tendsto ha hw).eventually_lt_const (lt_add_of_pos_right _ he)] with k h₁ h₂ h₃
  exact ⟨h₁, h₂, h₃⟩

/-- Along a fine choice of spacings the six pairs replace the tensor. -/
private theorem fine_negligible (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hL : IsLatticeStressTensor ν S z μ K Δ B Q E D)
    (hu : HasConstantNormalization ν S z Δ B Q E D u) (ha : Vanishing a) (hT : T.IsSymm)
    {t : ℕ → ℝ} (h₀ : ∀ j, 0 < t j) (ht : Tendsto t atTop (𝓝 0)) {κ : ℕ → ℕ}
    (hκ : StrictMono κ) (hf : ∀ j, Fine Δ z t a j (κ j)) :
    Negligible (a ∘ κ) (fun j => (faceScale Δ B (t j) * (z (a (κ j))).val ^ 2) •
      faces (steps t a j (κ j)).val T -
        insertion z (localTensor Δ B z D u) (a (κ j)) (.inr T)) := by
  have ha' : Vanishing (a ∘ κ) := ha.comp hκ.tendsto_atTop
  have he := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  let R (j : ℕ) : ℕ+ := steps t a j (κ j)
  have hR : Tendsto R atTop atTop := by
    refine tendsto_atTop.mpr fun N => ?_
    filter_upwards [eventually_ge_atTop N.val] with j hj
    exact hj.trans (hf j).long
  have hs : Tendsto (fun j => ((a ∘ κ) j).val * (R j).val) atTop (𝓝 (0 : ℝ)) := by
    have h₁ := (ht.div_const (Real.sqrt 2)).add he
    rw [zero_div, add_zero] at h₁
    exact squeeze_zero (fun j => mul_nonneg (a (κ j)).property.le (Nat.cast_nonneg _))
      (fun j => (hf j).short.le) h₁
  have hn := negligible_template hν hS h hL hu ha' hT (w := fun _ => .growing R)
    fun _ => ⟨hR, hs⟩
  have hY := tame_joint hν hS h (isLocalTensor Δ B z D u hν)
    (prediction_localTensor hν hS h hL hu) ha' (.inr T)
  have hr : Tendsto (fun j => faceRatio Δ z (t j) (a (κ j)) (R j)) atTop (𝓝 1) :=
    tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun _ => dist_nonneg) (fun j => (hf j).ratio.le) he)
  refine Eq.mp (congrArg (Negligible (a ∘ κ)) (funext fun j => ?_)) (negligible_rescale hY hn hr)
  exact congrArg (· - _) (faces_template (fun c => (hu.positive c).ne') B z D (h₀ j)
    (a (κ j)) j T R).symm

/-- The splitting of a tensor along any sequence of widths and points. -/
theorem quad_tendsto (hG : Limit.IsLimit ν z (localTensor Δ B z D u) a G) (ha : Vanishing a)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hL : IsLatticeStressTensor ν S z μ K Δ B Q E D)
    (hu : HasConstantNormalization ν S z Δ B Q E D u) (l : Fin n → Label) (hT : T.IsSymm)
    (I : List (Fin (n + 1) × Fin 3)) {t : ℕ → ℝ} (h₀ : ∀ j, 0 < t j)
    (ht : Tendsto t atTop (𝓝 0)) {x : ℕ → Config 2 (n + 1)} {y : Config 2 (n + 1)}
    (hy : Function.Injective y) (hx : Tendsto x atTop (𝓝 y)) :
    Tendsto (fun j => derivatives I (splitTensor G Δ B (t j) T l) (x j)) atTop
      (𝓝 (derivatives I (G (n + 1) (Fin.cons (.inr T) l)) y)) := by
  have hU := isLocalTensor Δ B z D u hν
  have hl : TameLabels z (localTensor Δ B z D u) := fun b hb q =>
    tame_joint hν hS h hU (prediction_localTensor hν hS h hL hu) hb q
  simp only [← faceLegs_split]
  refine Legs.transfer (L := fun j => faceLegs Δ B (t j) T) hG ha hν hl hy hx
    (w := fun j k i => offset (steps t a j k).val i.1 i.2.1) (P := Fine Δ z t a) ?_
    (fun j i => faceArm_tendsto ha (h₀ j) i.1 i.2.1)
    (fun j => fine_eventually hν hS h ha j (h₀ j)) l (s := fun _ _ => 0)
    (fun j k v => faceLegs_read hU z Δ B (t j) T (a k) (steps t a j k).val l v)
    (fun κ hκ hf => ⟨fine_negligible hν hS h hL hu ha hT h₀ ht hκ hf, ?_⟩) I
  · refine eventually_all.mpr fun i => ends_eventually hy hx ?_ (.of_forall fun j =>
      smul_ne_zero (h₀ j).ne' (Stress.faceDirection_ne_zero i.1 i.2.1))
    change Tendsto (fun j => t j • faceDirection i.1 i.2.1) atTop (𝓝 0)
    simpa only [zero_smul] using ht.smul_const (faceDirection i.1 i.2.1)
  · refine tendsto_const_nhds.congr fun j => ?_
    funext i
    simp [position]

/-- The splitting is uniform on compact sets of distinct points. This is
the statement about the stress tensor in the interface of the parts. -/
theorem quad (hG : Limit.IsLimit ν z (localTensor Δ B z D u) a G) (ha : Vanishing a)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hL : IsLatticeStressTensor ν S z μ K Δ B Q E D)
    (hu : HasConstantNormalization ν S z Δ B Q E D u) (n : ℕ) (l : Fin n → Label)
    (T : Stress.Tensor) (hT : T.IsSymm) (I : List (Fin (n + 1) × Fin 3))
    (A : Set (Config 2 (n + 1))) (hA : IsCompact A) (hi : ∀ x ∈ A, Function.Injective x)
    (ε : ℝ) (hε : 0 < ε) : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x ∈ A,
      |partialDerivatives I (splitTensor G Δ B r T l) x -
        partialDerivatives I (G (n + 1) (Fin.cons (.inr T) l)) x| < ε := by
  by_contra hn
  have hf : ∃ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ ∃ x ∈ A,
      ε ≤ |partialDerivatives I (splitTensor G Δ B r T l) x -
        partialDerivatives I (G (n + 1) (Fin.cons (.inr T) l)) x| := by
    refine (not_eventually.mp hn).and_eventually self_mem_nhdsWithin |>.mono fun r hr => ?_
    obtain ⟨hr, hr₀⟩ := hr
    push Not at hr
    exact ⟨hr₀, hr⟩
  obtain ⟨t, ht, hr⟩ := exists_seq_forall_of_frequently hf
  choose h₀ x hx hb using hr
  obtain ⟨y, hy, φ, hφ, hc⟩ := hA.tendsto_subseq hx
  have ht' : Tendsto (t ∘ φ) atTop (𝓝 0) :=
    (ht.mono_right nhdsWithin_le_nhds).comp hφ.tendsto_atTop
  have h₁ := quad_tendsto hG ha hν hS h hL hu l hT I (fun j => h₀ (φ j)) ht' (hi y hy) hc
  have h₂ := (hG.continuous (Fin.cons (.inr T) l) I (hi y hy)).tendsto.comp hc
  have h₃ := (h₁.sub h₂).abs
  change Tendsto _ _ (𝓝 |partialDerivatives I (G (n + 1) (Fin.cons (.inr T) l)) y -
    partialDerivatives I (G (n + 1) (Fin.cons (.inr T) l)) y|) at h₃
  rw [sub_self, abs_zero] at h₃
  obtain ⟨j, hj⟩ := (h₃.eventually_lt_const hε).exists
  exact (hb (φ j)).not_gt hj

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Compact
end
