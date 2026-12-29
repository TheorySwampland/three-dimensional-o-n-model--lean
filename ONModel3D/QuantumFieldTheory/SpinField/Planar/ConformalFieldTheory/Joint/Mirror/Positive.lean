module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Mirror.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Mirror.Reflect
import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Mirror.Congruence
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Lattice

/-!
# Reflection positivity of the joint kernel

The free state is reflection positive for every bounded measurable
function of finitely many spins beyond the mirror. For small spacings a
combination of words at positive times is such a function. Its square
converges to the reflected pairing of the joint kernel.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Mirror

open Critical NonGaussian Filter MeasureTheory Function
open QFTInfra.Foundation QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open QFTInfra.LatticeMaximalCorrelation (IsLocalL2)
open Stress.Conservation (frame)
open CurrentStressKernel (transform)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {U : LocalTensor}
  {z : Spacing → Spacing} {G : Mixed} {m n : ℕ}

/-- The two parts of every observable may be moved separately by a
bounded number of lattice steps. -/
theorem split_tendsto (hU : IsLocalTensor ν U)
    (hG : HasLatticeCorrelations ν (observable z U) G) (l : Fin n → Label) {x : Config 2 n}
    (hx : Injective x) (v : Spacing → Fin n → Bool → Site)
    (hv : ∀ a i b j, 0 ≤ v a i b j ∧ v a i b j ≤ 2) :
    Tendsto (fun a => ∫ σ, ∏ i, ∑ b, observable z U a (part b (l i))
      (Scaling.Collision.cell a (x i) + v a i b) σ ∂ν.toMeasure) atBot (𝓝 (G n l x)) := by
  have key (v : Spacing → Fin n → Bool → Site)
      (hv : ∀ a i b j, 0 ≤ v a i b j ∧ v a i b j ≤ 2) :
      Tendsto (fun a => ∫ σ, ∏ i, ∑ b, observable z U a (part b (l i))
        (Scaling.Collision.cell a (x i) + v a i b) σ ∂ν.toMeasure) atBot
        (𝓝 (∑ s : Fin n → Bool, G n (fun i => part (s i) (l i)) x)) := by
    refine (tendsto_finsetSum _ fun s _ => offset_tendsto hG (fun i => part (s i) (l i)) hx 2
      (fun a i => v a i (s i)) fun a i j => hv a i (s i) j).congr fun a => ?_
    simp only [latticeCorrelation]
    rw [← integral_finsetSum _ fun s _ => word_integrable hU z a _ _]
    refine integral_congr_ae (.of_forall fun σ => ?_)
    dsimp only
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    rfl
  have h₀ := key (fun _ _ _ => 0) fun _ _ _ _ => ⟨le_rfl, by norm_num⟩
  simp only [add_zero, part_sum] at h₀
  rw [tendsto_nhds_unique (word_tendsto hG l hx) h₀]
  exact key v hv

/-- The lattice pairing of a reflected word with another word converges
to the joint kernel at the reflected points. -/
theorem pairing_tendsto (hU : IsLocalTensor ν U)
    (hG : HasLatticeCorrelations ν (observable z U) G) (l : Fin m → Label)
    (k : Fin n → Label) {x : Config 2 m} {y : Config 2 n}
    (h : Injective (Fin.append (frame.mulVec ∘ x) y)) :
    Tendsto (fun a => ∫ σ,
      (∏ i, observable z U a (l i) (Scaling.Collision.cell a (x i)) (σ ∘ mirror)) *
        ∏ j, observable z U a (k j) (Scaling.Collision.cell a (y j)) σ ∂ν.toMeasure) atBot
      (𝓝 (G (m + n) (Fin.append (transform frame ∘ l) k)
        (Fin.append (frame.mulVec ∘ x) y))) := by
  refine (split_tendsto hU hG (Fin.append (transform frame ∘ l) k) h
    (fun a => Fin.append (fun i b => offset a (x i) b) fun _ _ => 0) fun a i b j => ?_).congr
      fun a => integral_congr_ae (.of_forall fun σ => ?_)
  · cases i using Fin.addCases with
    | left i => simpa only [Fin.append_left] using offset_bounds a (x i) b j
    | right i =>
      simp only [Fin.append_right, Pi.zero_apply]
      norm_num
  · dsimp only
    rw [Fin.prod_univ_add]
    simp only [Fin.append_left, Fin.append_right, comp_apply, add_zero, part_sum, offset,
      add_sub_cancel, ← observable_mirror hU]

private theorem mirror_measurable :
    Measurable fun σ : SpinConfiguration 2 => σ ∘ mirror :=
  Measurable.of_eval fun x => measurable_pi_apply (mirror x)

variable {N : ℕ} (w : Fin N → SeparatedKernel.PositiveWord 2 Label) (c : Fin N → ℝ)

/-- The value of one word on one configuration. -/
private def reading (z : Spacing → Spacing) (U : LocalTensor) (a : Spacing)
    (w : SeparatedKernel.PositiveWord 2 Label) (σ : SpinConfiguration 2) : ℝ :=
  ∏ i, observable z U a (w.label i) (Scaling.Collision.cell a (w.point i)) σ

private theorem combination_local (hU : IsLocalTensor ν U) (a : Spacing) {r : ℕ}
    (hr : ∀ (a : Spacing) (l : Label) (p : Site) (σ τ : SpinConfiguration 2),
      (∀ x ∈ box r, σ (p + x) = τ (p + x)) →
        observable z U a l p σ = observable z U a l p τ) :
    IsLocalL2 ν.toMeasure {y | ∃ i k, ∃ x ∈ box r,
        Scaling.Collision.cell a ((w i).point k) + x = y}
      fun σ => ∑ i, c i * reading z U a (w i) σ := by
  have hm : Measurable fun σ => ∑ i, c i * reading z U a (w i) σ :=
    Finset.measurable_sum _ fun i _ => (word_measurable hU z a _ _).const_mul (c i)
  choose C hC using fun i => word_bounded hU z a (w i).label
    fun k => Scaling.Collision.cell a ((w i).point k)
  refine ⟨hm, MemLp.of_bound hm.aestronglyMeasurable (∑ i, |c i| * C i)
    (.of_forall fun σ => ?_), fun σ τ h => ?_⟩
  · rw [Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hC i σ) (abs_nonneg _)
  · refine Finset.sum_congr rfl fun i _ => congrArg _ (Finset.prod_congr rfl fun k _ => ?_)
    exact hr a _ _ σ τ fun x hx => h _ ⟨i, k, x, hx, rfl⟩

private theorem combination_nonneg (hν : IsFreeBoundaryState betaChi ν)
    (hU : IsLocalTensor ν U) : ∀ᶠ a : Spacing in atBot,
      0 ≤ ∫ σ, (∑ i, c i * reading z U a (w i) σ) *
        ∑ i, c i * reading z U a (w i) (σ ∘ mirror) ∂ν.toMeasure := by
  obtain ⟨r, hr⟩ := exists_range hU z
  have he : ∀ᶠ a : Spacing in atBot, ∀ i k, ((r : ℝ) + 1) * a.val < (w i).point k 0 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun k => ?_
    have h := Scaling.tendsto_spacing_zero.const_mul ((r : ℝ) + 1)
    rw [mul_zero] at h
    exact h.eventually_lt_const ((w i).positive k)
  filter_upwards [he] with a ha
  refine ((Threshold.reflected hν).1.axis 0 1) _ ?_ ?_ _ (combination_local w c hU a hr)
  · refine (Set.finite_iUnion fun i => Set.finite_iUnion fun k => (box r).finite_toSet.image
      fun x => Scaling.Collision.cell a ((w i).point k) + x).subset ?_
    rintro y ⟨i, k, x, hx, rfl⟩
    exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨k, x, hx, rfl⟩⟩
  · rintro y ⟨i, k, x, hx, rfl⟩
    have h₁ : (r : ℤ) + 1 ≤ ⌊(w i).point k 0 / a.val⌋ := by
      rw [Int.le_floor, le_div_iff₀ a.property]
      push_cast
      exact (ha i k).le
    have h₂ : -(r : ℤ) ≤ x 0 := (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hx 0)).1
    change 1 ≤ 2 * (⌊(w i).point k 0 / a.val⌋ + x 0)
    omega

/-- Reflection positivity passes from the free state to the joint kernel. -/
theorem reflection_positive (hν : IsFreeBoundaryState betaChi ν) (hU : IsLocalTensor ν U)
    (hG : HasLatticeCorrelations ν (observable z U) G) :
    let θ := QFTInfra.CFT.reflection (axis (0 : Axis 2))
    SeparatedKernel.IsReflectionPositive G θ.mulVec (transform θ) := by
  intro θ N w c
  refine ge_of_tendsto (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
    (pairing_tendsto hU hG (w i).label (w j).label (mirror_injective (w i).distinct
      (w j).distinct (w i).positive (w j).positive)).const_mul (c i * c j))
    ((combination_nonneg (z := z) w c hν hU).mono fun a ha => ha.trans_eq ?_)
  have hi (i j : Fin N) : Integrable (fun σ =>
      reading z U a (w i) (σ ∘ mirror) * reading z U a (w j) σ) ν.toMeasure := by
    obtain ⟨C, hC⟩ := word_bounded hU z a (w i).label
      fun k => Scaling.Collision.cell a ((w i).point k)
    refine (word_integrable hU z a (w j).label _).bdd_mul
      ((word_measurable hU z a (w i).label _).comp mirror_measurable).aestronglyMeasurable
      (c := C) (.of_forall fun σ => hC (σ ∘ mirror))
  simp only [← integral_const_mul]
  symm
  rw [integral_congr_ae (g := fun σ => ∑ i, ∑ j, c i * c j *
    (reading z U a (w i) (σ ∘ mirror) * reading z U a (w j) σ)) (.of_forall fun σ => ?_)]
  · rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hi i j).const_mul _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => (hi i j).const_mul _]
    rfl
  · dsimp only
    rw [mul_comm, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Mirror
end
