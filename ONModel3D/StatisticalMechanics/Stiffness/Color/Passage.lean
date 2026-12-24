module

public import ONModel3D.StatisticalMechanics.Stiffness.Color.Approach
public import ONModel3D.StatisticalMechanics.Stiffness.Color.Confine
public import ONModel3D.StatisticalMechanics.Stiffness.Color.Squeeze
import Mathlib.Tactic.Linarith

/-! The kernels of free regions in small positive fields converge to the kernel of
the infinite volume. They dominate the kernels of fixed boxes, and their means
are at most the two-point functions of an axis orthogonal to the field,
continuity/scalar-variance/potential.md, section 5. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Color

open Filter MeasureTheory
open ExternalField (freeLaw)
open Frozen (IsSelectedState)
open LeeYang (mean)
open Mark (spinAction)
open QuantumFieldTheory.SpinField.Critical.Replacement (tendsto_box)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
open scoped InnerProductSpace Topology

variable {N : ℕ+} {β H h : ℝ} {e u f : Spin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {l : Filter (ℝ × Finset Site)} {Λ : Finset Site} {x y : Site}

/-- Free regions with positive fields whose laws approach a state. -/
structure IsApproach (β : ℝ) (e : Spin N) (H : ℝ) (ν : ProbabilityMeasure (SpinConfiguration N))
    (l : Filter (ℝ × Finset Site)) : Prop where
  neBot : l.NeBot
  field : Tendsto Prod.fst l (𝓝 H)
  positive : ∀ᶠ p in l, 0 < p.1
  region : Tendsto Prod.snd l atTop
  law : Tendsto (fun p => freeLaw β e p.1 p.2) l (𝓝 ν)

theorem exists_isApproach (hN : 2 ≤ N.val) (hβ : 0 < β) (hν : IsSelectedState β e H ν) :
    ∃ l, IsApproach β e H ν l := by
  obtain ⟨l, h1, h2, h3, h4, h5⟩ := exists_approach hN hβ hν
  exact ⟨l, h1, h2, h3, h4, h5⟩

theorem IsApproach.along (hl : IsApproach β e H ν l) (v : SpinSpace N) :
    Tendsto (fun p => along e p.1 v) l (𝓝 (along e H v)) := hl.field.mul_const _

theorem IsApproach.contains (hl : IsApproach β e H ν l) (Λ : Finset Site) :
    ∀ᶠ p in l, Λ ⊆ p.2 := hl.region.eventually (eventually_ge_atTop Λ)

/-- Every real coordinate is a signed amplitude. -/
theorem tinted_amplitude (v : SpinSpace N) (σ : SpinConfiguration N) :
    tinted (fun x => decide (0 ≤ coordinate v σ x)) (amplitude v σ) = coordinate v σ := by
  funext x
  change sign (decide (0 ≤ coordinate v σ x)) * |coordinate v σ x| = coordinate v σ x
  rcases le_or_gt 0 (coordinate v σ x) with h | h
  · simp [sign, h, abs_of_nonneg h]
  · simp [sign, not_le.mpr h, abs_of_neg h]

theorem continuous_confine (Λ : Finset Site) : Continuous (confine Λ) :=
  continuous_pi fun x => by
    unfold confine
    split_ifs
    exacts [continuous_apply x, continuous_const]

theorem continuous_freeKernel (β s : ℝ) (Λ : Finset Site) (v : SpinSpace N) (x y : Site) :
    Continuous fun σ : SpinConfiguration N => boxKernel β s Λ (confine Λ (amplitude v σ)) x y :=
  (continuous_boxKernel β Λ x y).comp
    (continuous_const.prodMk ((continuous_confine Λ).comp (continuous_amplitude v)))

theorem within_fill (v : SpinSpace N) (τ : SpinConfiguration N) (η : Pattern N Λ) :
    within Λ (coordinate v (fillRegion Λ τ η)) = Mark.along v (Mark.vectors η) := by
  funext i
  rw [within, coordinate, fillRegion, dite_eq_left i.property]
  rfl

/-- The mean of the free kernel is at most a two-point function. -/
theorem integral_freeKernel_le (hN : 2 ≤ N.val) (hβ : 0 ≤ β) (hh : 0 ≤ h)
    (hu : 0 ≤ ⟪e.val, u.val⟫_ℝ) (hf : ⟪e.val, f.val⟫_ℝ = 0) (hx : x ∈ Λ) (hy : y ∈ Λ) :
    ∫ σ, boxKernel β (along e h u.val) Λ (confine Λ (amplitude u.val σ)) x y
        ∂(freeLaw β e h Λ).toMeasure ≤
      ∫ σ, coordinate f.val σ x * coordinate f.val σ y ∂(freeLaw β e h Λ).toMeasure := by
  have hs : 0 ≤ along e h u.val := mul_nonneg hh hu
  have hc : Continuous fun σ : SpinConfiguration N =>
      boxKernel β (along e h u.val) Λ (confine Λ (coordinate u.val σ)) x y :=
    (continuous_boxKernel β Λ x y).comp
      (continuous_const.prodMk ((continuous_confine Λ).comp (continuous_coordinate u.val)))
  refine (integral_mono (integrable_spin (continuous_freeKernel β _ Λ u.val x y))
    (integrable_spin hc) fun σ => ?_).trans_eq ?_
  · have h1 := boxKernel_le_tinted hβ (confine_nonneg (Λ := Λ) (amplitude_nonneg u.val σ))
      (abs_of_nonneg hs).le Λ (fun x => decide (0 ≤ coordinate u.val σ x)) x y
    rwa [tinted_confine, tinted_amplitude] at h1
  · have hc' : Continuous fun σ : SpinConfiguration N =>
        coordinate f.val σ x * coordinate f.val σ y :=
      (continuous_coordinate_at f.val x).mul (continuous_coordinate_at f.val y)
    rw [integral_free β e h Λ hc, integral_free β e h Λ hc']
    have h1 := Mark.mean_axisKernel (J := inner β Λ) (H := fun _ => h • e.val) hN
      (inner_symm β Λ) (norm_eq_of_mem_sphere u) (norm_eq_of_mem_sphere f)
      (fun _ => by rw [real_inner_smul_left, hf, mul_zero]) ⟨x, hx⟩ ⟨y, hy⟩
    refine Eq.trans (congrArg _ (funext fun η => ?_)) (h1.trans (congrArg _ (funext fun η => ?_)))
    · rw [boxKernel_confine β _ _ hx hy, within_fill, Mark.axisKernel]
      exact congrArg (Mark.kernel _ · _ _ _) (funext fun i => (along_field e h u.val i).symm)
    · rw [← within_fill f.val (fun _ => e) η]
      rfl

/-- The box kernels converge in mean. -/
theorem tendsto_integral_boxKernel (hβ : 0 ≤ β) {s : ℝ} (hs : 0 ≤ s) (u : Spin N) (x y : Site) :
    Tendsto (fun n => ∫ σ, boxKernel β s (box n) (amplitude u.val σ) x y ∂ν.toMeasure) atTop
      (𝓝 (∫ σ, kernel β s (amplitude u.val σ) x y ∂ν.toMeasure)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => (integrable_boxKernel hβ hs u (box n) x y).aestronglyMeasurable)
    (integrable_const _) (fun n => .of_forall fun σ => ?_)
    (.of_forall fun σ => (tendsto_boxKernel hβ hs (amplitude_nonneg _ σ) x y).comp tendsto_box)
  rw [Real.norm_of_nonneg (boxKernel_nonneg hβ _ _ _ x y)]
  exact (boxKernel_le_mul hβ hs (amplitude_nonneg _ σ) _ x y).trans (amplitude_mul_le_one u σ x y)

/-- The free kernels are near the kernel of the infinite volume. -/
theorem near_kernel (hN : 2 ≤ N.val) (hν : IsSelectedState β e H ν) (hβ : 0 < β)
    (hl : IsApproach β e H ν l) (hu : 0 ≤ ⟪e.val, u.val⟫_ℝ) (hf : ⟪e.val, f.val⟫_ℝ = 0)
    (x y : Site) : Near l (fun p => freeLaw β e p.1 p.2) ν
      (fun p σ => boxKernel β (along e p.1 u.val) p.2 (confine p.2 (amplitude u.val σ)) x y)
        fun σ => kernel β (along e H u.val) (amplitude u.val σ) x y := by
  have hs : 0 ≤ along e H u.val := mul_nonneg hν.strength hu
  refine .of_lower hl.law (.of_forall fun p => integrable_spin (continuous_freeKernel β _ _ _ x y))
    (integrable_kernel hβ.le hs u x y) (fun ε hε => ?_) fun ε hε => ?_
  · have h1 := tendsto_map hl.law ⟨fun σ => coordinate f.val σ x * coordinate f.val σ y,
      (continuous_coordinate_at f.val x).mul (continuous_coordinate_at f.val y)⟩
    rw [integral_kernel hN hν hβ hu hf x y]
    filter_upwards [h1.eventually_lt_const (lt_add_of_pos_right _ hε), hl.positive,
      hl.contains {x, y}] with p h2 h3 h4
    exact (integral_freeKernel_le hN hβ.le h3.le hu hf (h4 (by simp)) (h4 (by simp))).trans h2.le
  · obtain ⟨n, hn⟩ := ((tendsto_integral_boxKernel (ν := ν) hβ.le hs u x y).eventually_const_lt
      (sub_lt_self _ hε)).exists
    have hF : Continuous fun p : ℝ × SpinConfiguration N =>
        boxKernel β p.1 (box n) (amplitude u.val p.2) x y :=
      (continuous_boxKernel β (box n) x y).comp
        (continuous_fst.prodMk ((continuous_amplitude u.val).comp continuous_snd))
    refine ⟨⟨_, hF.comp (Continuous.prodMk_right (along e H u.val))⟩, ?_, fun σ =>
      boxKernel_le_kernel hβ.le hs (amplitude_nonneg _ σ) _ x y, (sub_lt_iff_lt_add.mp hn).le⟩
    filter_upwards [(hl.along u.val).eventually (eventually_uniform hF _ hε), hl.positive,
      hl.contains (box n)] with p h2 h3 h4 σ
    have h5 := (abs_le.mp (h2 σ)).1
    have h6 := boxKernel_le_confine hβ.le (mul_nonneg h3.le hu) (amplitude_nonneg u.val σ) h4 x y
    change boxKernel β (along e H u.val) (box n) (amplitude u.val σ) x y ≤ _
    linarith

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Color
end
