module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Mixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Splitting.Diagonal

/-!
# Removing the derivative of an unseen vector

A degree-two vector is tested first against a single separated
degree-three insertion. The resulting limit vanishes on a neighborhood
of the origin. Its derivative therefore vanishes without a limit
exchange in lattice difference quotients.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

namespace Gap

open Construction
open QFTInfra.Lattice.MaximalCorrelation (axisReflection)
open QFTInfra.CFT
open Response (mesh mesh_val mesh_vanishing)

variable {ν q : ProbabilityMeasure (SpinConfiguration 2)} {t s L : ℕ}
    {X H : Observable} {C a p : ℝ}

variable {n : ℕ → ℕ} {c : Part} {Z : Local c n} {u : ℝ} {Q : Tests}

/-- Translation of the center under reflection in the wall of height `h`. -/
def twice (h : ℕ) : Site := (2 * h) • Pi.single 2 1

theorem mirror_eq (hX : Admissible c X)
    (ν : ProbabilityMeasure (SpinConfiguration 2)) (h : ℕ) :
    Shell.mirror ν X h = Real.sqrt (mixed ν X X 0 (twice h)) := by
  have hz (σ : SpinConfiguration 2) : QFTInfra.Lattice.MaximalCorrelation.translate 0 σ = σ := by
    funext u
    simp [QFTInfra.Lattice.MaximalCorrelation.translate]
  have he (σ : SpinConfiguration 2) :
      σ ∘ axisReflection 2 (2 * h) =
        QFTInfra.Lattice.MaximalCorrelation.translate (twice h) σ ∘ axisReflection 2 0 := by
    funext x
    apply congrArg σ
    funext i
    by_cases hi : i = 2
    · subst i
      simp [twice, axisReflection, sub_eq_add_neg]
    · simp [twice, axisReflection, hi]
  have hw (σ : SpinConfiguration 2) : X (σ ∘ axisReflection 2 0) = X σ := by
    cases c with
    | diagonal => exact hX.diagonal_axis _ _
    | shear => exact hX.shear_axis_two _
  simp only [Shell.mirror, mixed, hz, he, hw]

theorem twice_limit (hn : Tendsto n atTop atTop) (hu : 0 < u) :
    Tendsto (fun k => position (mesh (n k)) (twice ⌊u * n k⌋₊)) atTop
      (𝓝 ((2 * u) • axis (d := 2) 2)) := by
  have ht : Tendsto (fun j => (⌊u * n j⌋₊ : ℝ) / n j) atTop (𝓝 u) :=
    (tendsto_nat_floor_mul_div_atTop hu.le).comp (tendsto_natCast_atTop_atTop.comp hn)
  refine ((ht.const_mul 2).smul_const _).congr' ?_
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with j hj
  funext i
  by_cases hi : i = 2
  · subst i
    simp [position, mesh_val hj, twice, axis, div_eq_mul_inv]
    ring
  · simp [position, twice, axis, hi]

/-- Degree-two invisible insertions are silent in the whole-lattice
state. This only involves bounded tests on the exterior. -/
def LowerVacuum (ν : ProbabilityMeasure (SpinConfiguration 2)) (Q : Tests) : Prop :=
  ∀ n : ℕ → ℕ, Tendsto n atTop atTop → ∀ V : PointSource n, V.Degree 2 →
    V.Invisible ν Q → V.Silent ν

/-- The part of the derivative classification tested on one translated
copy of the original insertion. The three vector components and the
degree-three insertion are on the same subsequence. -/
def Gradient (ν : ProbabilityMeasure (SpinConfiguration 2)) (Q : Tests)
    (Z : Local c n) (u : ℝ) : Prop :=
  ∃ (V : Fin 3 → PointSource n) (F : Fin 3 → Fin 3 → ℝ → ℝ),
    (∀ j, (V j).Degree 2 ∧ (V j).Invisible ν Q) ∧
    (∀ i j, ∀ᶠ t in 𝓝 (0 : ℝ), Tendsto
      (fun k => mixed ν ((V j).X k) (Z.X k)
        (Stencil.site (mesh (n k)) (t • axis (d := 2) i)) (twice ⌊u * n k⌋₊))
      atTop (𝓝 (F i j t))) ∧
    Tendsto (fun k => mixed ν (Z.X k) (Z.X k) 0 (twice ⌊u * n k⌋₊)) atTop
      (𝓝 (∑ i, ∑ j, polarization c i j * deriv (F i j) 0))

theorem Gradient.mirror_zero (hg : Gradient ν Q Z u)
    (hν : IsFreeBoundaryState betaChi ν) (hw : WallComparison ν)
    (h4 : Fourth ν a) (ha : 2 < a) (hv : LowerVacuum ν Q)
    (hn : Tendsto n atTop atTop) (hz : Z.Degree 3) (hu : 0 < u) :
    Tendsto (fun k => Shell.mirror ν (Z.X k) ⌊u * n k⌋₊) atTop (𝓝 0) := by
  obtain ⟨V, F, hV, hF, hZ⟩ := hg
  have hy := twice_limit hn hu
  have hp : (2 * u) • axis (d := 2) 2 ≠ 0 := by
    apply smul_ne_zero (by positivity)
    intro he
    simpa [axis] using congrFun he 2
  have hd (i j : Fin 3) : deriv (F i j) 0 = 0 := by
    have hf : F i j =ᶠ[𝓝 0] fun _ => 0 := by
      have hsep : ∀ᶠ t : ℝ in 𝓝 0, t • axis (d := 2) i ≠ (2 * u) • axis (d := 2) 2 := by
        have ht : Tendsto (fun t : ℝ => t • axis (d := 2) i) (𝓝 0) (𝓝 0) := by
          simpa only [zero_smul] using!
            (show Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0) from tendsto_id).smul_const (axis (d := 2) i)
        exact ht.eventually (eventually_ne_nhds hp.symm)
      filter_upwards [hF i j, hsep] with t ht hne
      have hx := Stencil.tendsto_site (a := mesh ∘ n) (mesh_vanishing.comp hn)
        (tendsto_const_nhds (x := t • axis (d := 2) i))
      exact tendsto_nhds_unique ht (mixed_zero hν hw hn hx hy hne
        (fun _ => h4.prediction_zero (lt_trans (by norm_num) ha) ha hn (hV j).1
          (hv n hn _ (hV j).1 (hV j).2)) hz.source)
    exact hf.deriv_eq.trans (deriv_const _ _)
  simp only [hd, mul_zero, Finset.sum_const_zero] at hZ
  have hlim := (Real.continuous_sqrt.tendsto _).comp hZ
  rw [Real.sqrt_zero] at hlim
  exact hlim.congr fun k => (mirror_eq (Z.admissible k) ν _).symm


/-- The cubic classification, restricted to a single mirror. The
subsequence is allowed to depend on the physical height. -/
def CubicReduction (ν : ProbabilityMeasure (SpinConfiguration 2)) (Q : Tests)
    (c : Part) : Prop :=
  ∀ n : ℕ → ℕ, Tendsto n atTop atTop → ∀ Z : Local c n, Z.Degree 3 →
    Z.Invisible ν Q → ∀ u : ℝ, 0 < u → u < 1 →
      ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ), Gradient ν Q (Z.along hφ.tendsto_atTop) u

theorem CubicReduction.vanishes (hr : CubicReduction ν Q c)
    (hν : IsFreeBoundaryState betaChi ν) (hw : WallComparison ν)
    (h4 : Fourth ν a) (ha : 2 < a) (hv : LowerVacuum ν Q)
    (hn : Tendsto n atTop atTop) (hz : Z.Degree 3) (hi : Z.Invisible ν Q) :
    Z.Vanishes ν := by
  intro u hu hu'
  rw [Metric.tendsto_nhds]
  by_contra! hf
  obtain ⟨d, hd, hb⟩ := hf
  have he (i : ℕ) : ∃ j, i ≤ j ∧
      d ≤ dist (Shell.mirror ν (Z.X j) ⌊u * n j⌋₊) 0 := by
    obtain ⟨j, hj, hj'⟩ := (hb.and_eventually (eventually_ge_atTop i)).exists
    exact ⟨j, hj', hj⟩
  choose i hi' hbad using he
  have ht : Tendsto i atTop atTop := tendsto_atTop_mono hi' tendsto_id
  obtain ⟨φ, hφ, hg⟩ := hr _ (hn.comp ht) _ (hz.along ht) (hi.along ht) u hu hu'
  have hl := hg.mirror_zero hν hw h4 ha hv ((hn.comp ht).comp hφ.tendsto_atTop)
    ((hz.along ht).along hφ.tendsto_atTop) hu
  obtain ⟨j, hj⟩ := (Metric.tendsto_nhds.mp hl d hd).exists
  exact (hbad (φ j)).not_gt hj

/-- Closure of the full degree-three null space in either cubic type. -/
theorem CubicReduction.closedAt (hr : CubicReduction ν Q c)
    (hν : IsFreeBoundaryState betaChi ν) (hw : WallComparison ν)
    (h4 : Fourth ν a) (ha : 2 < a) (hv : LowerVacuum ν Q) (hd : Shell.Detects ν) :
    ClosedAt ν Q c 3 :=
  closedAt_of_mirror hd fun _ hn _ hz hi => hr.vanishes hν hw h4 ha hv hn hz hi

end Gap

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end
