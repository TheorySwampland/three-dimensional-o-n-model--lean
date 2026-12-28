module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify.Nonzero
public import UniqueCFT.Field.AnalyticGeometry
public import Mathlib.Analysis.Analytic.Uniqueness

/-!
# The spin-one square of the critical magnetization is positive

A limit kernel of one bond and two spins would vanish in an open set of
configurations, and then everywhere by analyticity. One nonzero value
of the kernel excludes this.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify

open Critical NonGaussian Scaling Filter MeasureTheory Recovery QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.Field.CorrelationFunction
open Stress (magneticExtension_conformal magneticExtension_spin)
open Current.Lattice.Bound (IsLimit)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → slide
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ}
    {α : ℕ → Spacing} {G : Mixed} {x₀ y₀ : Point 2} {i : Fin 3} {n : ℕ}

theorem observable_shift (z : Spacing → Spacing) (b : Spacing) (l : Label) (p w : Site)
    (σ : SpinConfiguration 2) :
    observable z b l (w + p) σ = observable z b l p (slide w σ) := by
  rcases l with v | ⟨_, u⟩
  · rfl
  · simp only [observable, Current.bond, StatisticalMechanics.Stiffness.current, slide, add_assoc]

/-- Lattice correlations do not change under a common translation. -/
theorem correlation_shift (hν : IsFreeBoundaryState betaChi ν) (z : Spacing → Spacing)
    (b : Spacing) (l : Fin n → Label) (p : Fin n → Site) (w : Site) :
    latticeCorrelation ν (observable z) b l (fun j => w + p j) =
      latticeCorrelation ν (observable z) b l p := by
  have hm : Measurable fun σ => ∏ j, observable z b (l j) (p j) σ :=
    Finset.measurable_fun_prod _ fun j _ => by
      rcases l j with v | ⟨_, u⟩
      · have hv (x : Site) : Continuous fun σ : SpinConfiguration 2 => (σ x).val := by
          have h : Continuous fun σ : SpinConfiguration 2 => σ x := continuous_apply x
          exact continuous_subtypeVal.comp h
        have hs (k : Fin 2) (x : Site) : Continuous fun σ : SpinConfiguration 2 => (σ x).val k :=
          (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp (hv x)
        exact (continuous_const.mul (continuous_finsetSum _ fun k _ =>
          continuous_const.mul (hs k _))).measurable
      · exact (continuous_const.mul (continuous_finsetSum _ fun k _ =>
          continuous_const.mul (bond_continuous k _))).measurable
  simp only [latticeCorrelation, observable_shift]
  exact Stress.Fixed.integral_translate hν w hm

theorem limit_shift (hν : IsFreeBoundaryState betaChi ν) (hα : Vanishing α)
    (hG : IsLimit ν z α G) (l : Fin n → Label) {y : Config 2 n} (hy : Function.Injective y)
    (v : Point 2) : G n l (fun j => v + y j) = G n l y := by
  have hy' : Function.Injective fun j => v + y j := fun _ _ h => hy (add_left_cancel h)
  let p (k : ℕ) : Fin n → Site := Scaling.Collision.cell (α k) ∘ y
  let w (k : ℕ) : Site := Scaling.Collision.cell (α k) v
  have hp : Tendsto (fun k => Stress.position (α k) ∘ p k) atTop (𝓝 y) :=
    Current.Lattice.Bound.tendsto_cell hα tendsto_const_nhds
  have hw : Tendsto (fun k => Stress.position (α k) (w k)) atTop (𝓝 v) := by
    have h := Current.Lattice.Bound.tendsto_cell (n := 1) hα
      (tendsto_const_nhds (x := fun _ => v))
    exact tendsto_pi_nhds.mp h 0
  have hs : Tendsto (fun k => Stress.position (α k) ∘ fun j => w k + p k j) atTop
      (𝓝 fun j => v + y j) := by
    refine tendsto_pi_nhds.mpr fun j => ?_
    refine (hw.add (tendsto_pi_nhds.mp hp j)).congr fun k => ?_
    funext m
    simp only [Pi.add_apply, Function.comp_apply, Stress.position, Int.cast_add, mul_add]
  have h₁ := hG.tendsto l hy' hs
  simp only [correlation_shift hν] at h₁
  exact tendsto_nhds_unique h₁ (hG.tendsto l hy hp)

theorem skew_analytic (hG : IsLimit ν z α G) (i : Fin 3) :
    AnalyticOnNhd ℝ (skew G i) {v | Function.Injective v} :=
  fun v hv => (hG.analytic 3 _ v hv).sub (hG.analytic 3 _ v hv)

private theorem abs_sign {t : ℝ} (ht : t ≠ 0) : ∃ s : ℝ, |s| = 1 ∧ s * t = |t| := by
  rcases lt_or_gt_of_ne ht with h | h
  · exact ⟨-1, by simp, by rw [abs_of_neg h, neg_one_mul]⟩
  · exact ⟨1, abs_one, by rw [abs_of_pos h, one_mul]⟩

/-- The kernel vanishes when both spins lie above the bond. -/
theorem half_zero (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hc : CubeRecovery ν S z μ) (h₀ : HasSpinOne (K 4) Δ 0) (hα : Vanishing α)
    (hG : IsLimit ν z α G) (i : Fin 3) (hx : 0 < x₀ 0) (hy : 0 < y₀ 0) (hne : x₀ ≠ y₀) :
    skew G i ![0, x₀, y₀] = 0 := by
  by_contra hz
  have hx₀ : x₀ ≠ 0 := fun he => by simp [he] at hx
  have hy₀ : y₀ ≠ 0 := fun he => by simp [he] at hy
  have hv : Function.Injective ![0, x₀, y₀] := by
    intro j k he
    fin_cases j <;> fin_cases k <;> first
      | rfl
      | exact absurd he hx₀.symm
      | exact absurd he hy₀.symm
      | exact absurd he hx₀
      | exact absurd he hne
      | exact absurd he hy₀
      | exact absurd he hne.symm
  obtain ⟨s, hs, hs'⟩ := abs_sign hz
  let c := |skew G i ![0, x₀, y₀]| / 2
  have hc₀ : 0 < c := half_pos (abs_pos.mpr hz)
  have h₁ : ∀ᶠ v in 𝓝 ![0, x₀, y₀], c < s * skew G i v := by
    have ht := ((skew_analytic hG i _ hv).continuousAt.tendsto).const_mul s
    rw [hs'] at ht
    exact ht.eventually_const_lt (half_lt_self (abs_pos.mpr hz))
  have h₂ : ∀ᶠ v : Config 2 3 in 𝓝 ![0, x₀, y₀], 0 < v 1 0 ∧ 0 < v 2 0 := by
    have hc (j : Fin 3) : Continuous fun v : Config 2 3 => v j 0 :=
      (continuous_apply 0).comp (continuous_apply j)
    exact ((hc 1).tendsto _ |>.eventually_const_lt hx).and
      ((hc 2).tendsto _ |>.eventually_const_lt hy)
  have h₃ := (Stress.Fixed.Construction.isOpen_injective_config 3).mem_nhds hv
  obtain ⟨δ, hδ, hh⟩ := Metric.eventually_nhds_iff.mp (h₁.and (h₂.and h₃))
  have hsub (v : Config 2 3) (hv' : v ∈ near (δ / 2) x₀ y₀) : dist v ![0, x₀, y₀] < δ := by
    refine lt_of_le_of_lt ((dist_pi_le_iff (half_pos hδ).le).mpr fun j => ?_) (half_lt_self hδ)
    fin_cases j
    · exact hv'.1
    · exact hv'.2.1
    · exact hv'.2.2
  exact no_sign hν hS h ht hc h₀ hα hG (half_pos hδ) hc₀ hs
    (fun v hv' => (hh (hsub v hv')).2.2) (fun v hv' => (hh (hsub v hv')).2.1)
    fun v hv' => (hh (hsub v hv')).1.le

theorem skew_zero (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hc : CubeRecovery ν S z μ) (h₀ : HasSpinOne (K 4) Δ 0) (hα : Vanishing α)
    (hG : IsLimit ν z α G) (i : Fin 3) {v : Config 2 3} (hv : Function.Injective v) :
    skew G i v = 0 := by
  have hh (w : Config 2 3) (hw : Function.Injective w) (h₁ : w 0 0 < w 1 0) (h₂ : w 0 0 < w 2 0) :
      skew G i w = 0 := by
    have he : (fun j => -w 0 + w j) = ![0, w 1 - w 0, w 2 - w 0] := by
      funext j
      fin_cases j <;> simp [sub_eq_add_neg, add_comm]
    have hs := half_zero hν hS h ht hc h₀ hα hG i (x₀ := w 1 - w 0) (y₀ := w 2 - w 0)
      (sub_pos.mpr h₁) (sub_pos.mpr h₂) fun hne => absurd (hw (sub_left_injective hne)) (by decide)
    rw [skew, ← he, limit_shift hν hα hG _ hw, limit_shift hν hα hG _ hw] at hs
    exact hs
  let u : Config 2 3 := ![0, Pi.single 0 1, Pi.single 0 2]
  have hu₀ (j : Fin 3) : u j 0 = j.val := by fin_cases j <;> simp [u]
  have hu : Function.Injective u := fun j k he => by
    have h₁ := congrFun he 0
    rw [hu₀, hu₀] at h₁
    exact Fin.ext (by exact_mod_cast h₁)
  have hev : skew G i =ᶠ[𝓝 u] 0 := by
    have hc (j : Fin 3) : Continuous fun v : Config 2 3 => v j 0 :=
      (continuous_apply 0).comp (continuous_apply j)
    have h₁ := (isOpen_lt (hc 0) (hc 1)).mem_nhds (show u 0 0 < u 1 0 by rw [hu₀, hu₀]; norm_num)
    have h₂ := (isOpen_lt (hc 0) (hc 2)).mem_nhds (show u 0 0 < u 2 0 by rw [hu₀, hu₀]; norm_num)
    filter_upwards [h₁, h₂, (Stress.Fixed.Construction.isOpen_injective_config 3).mem_nhds hu]
      with w w₁ w₂ w₃
    exact hh w w₃ w₁ w₂
  exact (skew_analytic hG i).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (UniqueCFT.isPreconnected_distinct_config 3) hu hev hv

/-- One nonzero value of a limit of the bond correlations makes the
spin-one coefficient of the magnetization positive. -/
theorem spinOne_pos (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hc : CubeRecovery ν S z μ) (hB : HasSpinOne (K 4) Δ B) (hα : Vanishing α)
    (hG : IsLimit ν z α G)
    (hne : ∃ (i : Fin 3) (v : Config 2 3), Function.Injective v ∧ skew G i v ≠ 0) : 0 < B := by
  have hu := Stress.Shear.Angle.radius_e 0
  have he : B = SpinOne.spinOneValue (K 4) Δ :=
    tendsto_nhds_unique (hB _ hu) (SpinOne.hasSpinOne hν hS h _ hu)
  have hn : 0 ≤ B := by
    rw [he]
    exact SpinOne.spinOneValue_nonneg (magneticExtension_conformal hν hS h)
      fun l x _ => congrFun (magneticExtension_spin K 4 l) x
  refine lt_of_le_of_ne hn fun hz => ?_
  rw [← hz] at hB
  obtain ⟨i, v, hv, hv'⟩ := hne
  exact hv' (skew_zero hν hS h ht hc hB hα hG i hv)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify
end
