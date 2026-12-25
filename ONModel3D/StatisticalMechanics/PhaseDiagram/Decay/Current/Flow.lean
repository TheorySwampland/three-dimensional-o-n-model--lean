module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Current.Axial

/-! Reflection in a plane orthogonal to the first axis reverses a bond along
that axis, so the correlation of the normal current is a reflected square,
ward/peak.md, first section. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Current

open MeasureTheory ProbabilityTheory
open QuantumFieldTheory.SpinField
open QFTInfra.LatticeMaximalCorrelation (Normal IsLocalL2 axisReflection)

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}

/-- The current of the bond along the first axis that starts at `x`. -/
def edge (i j : Fin N) (x : Site) : SpinConfiguration N → ℝ :=
  Critical.Cut.current i j x (x + Pi.single 0 1)

theorem continuous_edge (i j : Fin N) (x : Site) : Continuous (edge i j x) :=
  Critical.Cut.continuous_current i j _ _

theorem integrable_of_continuous {X : SpinConfiguration N → ℝ} (hX : Continuous X) :
    Integrable X ν.toMeasure := hX.integrable_of_hasCompactSupport (.of_compactSpace _)

theorem edge_local (ν : ProbabilityMeasure (SpinConfiguration N)) (i j : Fin N) (x : Site) :
    IsLocalL2 ν.toMeasure {x, x + Pi.single 0 1} (edge i j x) := by
  have hc := continuous_edge i j x
  refine ⟨hc.measurable,hc.memLp_of_hasCompactSupport (.of_compactSpace _),fun σ τ h => ?_⟩
  simp only [edge,Critical.Cut.current,Critical.Cut.cross,h x (by simp),
    h (x + Pi.single 0 1) (by simp)]

theorem cross_mean (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (x y : Site) :
    ∫ σ, Critical.Cut.cross i j x y σ ∂ν.toMeasure = 0 :=
  (signed h).2.1.coordinate_pair_zero hij x y

theorem edge_mean (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (x : Site) :
    ∫ σ, edge i j x σ ∂ν.toMeasure = 0 := by
  unfold edge Critical.Cut.current
  rw [integral_sub (integrable_of_continuous (Critical.Cut.continuous_cross i j _ _))
    (integrable_of_continuous (Critical.Cut.continuous_cross i j _ _)),
    cross_mean h hij,cross_mean h hij,sub_zero]

theorem covariance_mean {X Y : SpinConfiguration N → ℝ} (hX : Continuous X) (hY : Continuous Y)
    (h : ∫ σ, X σ ∂ν.toMeasure = 0) :
    covariance X Y ν.toMeasure = ∫ σ, X σ * Y σ ∂ν.toMeasure := by
  rw [covariance_eq_sub (hX.memLp_of_hasCompactSupport (.of_compactSpace _))
    (hY.memLp_of_hasCompactSupport (.of_compactSpace _)),h,zero_mul,sub_zero]
  rfl

theorem edge_shift (h : Threshold.BoundaryState β ν) (i j : Fin N) (x : Site) (R : ℕ) :
    ∫ σ, edge i j x σ * edge i j (x + axis R) σ ∂ν.toMeasure = -flow i j ν R := by
  have hm := h.stationary x
  have hc : Continuous fun σ : SpinConfiguration N => edge i j 0 σ * edge i j (axis R) σ :=
    (continuous_edge i j _).mul (continuous_edge i j _)
  have hi := integral_map (μ := ν.toMeasure) hm.measurable.aemeasurable (f := fun σ => edge i j 0 σ *
    edge i j (axis R) σ) hc.aestronglyMeasurable
  rw [hm.map_eq] at hi
  have h1 : axis 1 = (0 : Site) + Pi.single 0 1 := by simp [axis]
  have h2 : axis (R+1) = axis R + Pi.single 0 1 := by
    rw [axis,axis,← Pi.single_add,Nat.cast_succ]
  rw [flow,neg_neg,h1,h2]
  refine Eq.trans ?_ hi.symm
  apply integral_congr_ae
  filter_upwards with σ
  simp only [edge,Critical.Cut.current,Critical.Cut.cross,add_zero,zero_add,add_assoc]

theorem edge_mirror (i j : Fin N) (x : Site) (k : ℤ) (σ : SpinConfiguration N) :
    edge i j x (σ ∘ (Normal.axis 0).mirror k) =
      -edge i j (x + Pi.single 0 (k - 2 * x 0 - 1)) σ := by
  have h1 : (Normal.axis 0).mirror k x = x + Pi.single 0 (k - 2 * x 0 - 1) + Pi.single 0 1 := by
    rw [Normal.axis_mirror]
    funext b
    by_cases hb : b = 0
    · subst b
      simp [axisReflection]
      ring
    · simp [axisReflection,hb]
  have h2 : (Normal.axis 0).mirror k (x + Pi.single 0 1) =
      x + Pi.single 0 (k - 2 * x 0 - 1) := by
    rw [Normal.axis_mirror]
    funext b
    by_cases hb : b = 0
    · subst b
      simp [axisReflection]
      ring
    · simp [axisReflection,hb]
  simp only [edge,Critical.Cut.current,Critical.Cut.cross,Function.comp_apply,h1,h2]
  ring

/-- The reflected square of the bond at `x` is the current correlation at
the distance of the bond from its mirror image. -/
theorem edge_square (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (x : Site) (k : ℤ) :
    covariance (edge i j x) (fun σ => edge i j x (σ ∘ (Normal.axis 0).mirror k)) ν.toMeasure =
      flow i j ν (2 * x 0 + 1 - k).natAbs := by
  simp only [edge_mirror]
  refine (covariance_mean (continuous_edge i j x) (continuous_edge i j _).neg
    (edge_mean h hij x)).trans ?_
  simp only [Pi.neg_apply,mul_neg,integral_neg]
  rw [neg_eq_iff_eq_neg]
  rcases le_total 0 (k - 2 * x 0 - 1) with hk | hk
  · rw [← edge_shift h i j x,axis,show ((2 * x 0 + 1 - k).natAbs : ℤ) = k - 2 * x 0 - 1 by omega]
  · rw [← edge_shift h i j (x + Pi.single 0 (k - 2 * x 0 - 1)),axis,
      show ((2 * x 0 + 1 - k).natAbs : ℤ) = -(k - 2 * x 0 - 1) by omega,add_assoc,
      ← Pi.single_add,add_neg_cancel,Pi.single_zero,add_zero]
    simp only [mul_comm]

theorem flow_pair (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (R : ℕ) :
    (Normal.axis 0).pair ν.toMeasure 0 (edge i j 0) (edge i j 0) R = flow i j ν (R+1) := by
  rw [Normal.pair,edge_square h hij]
  congr 1
  rw [Pi.zero_apply]
  omega

private theorem edge_half : ({(0 : Site), 0 + Pi.single 0 1} : Set Site) ⊆
    {x | 0 ≤ (Normal.axis 0).ht x} := by
  rintro x (rfl | rfl) <;> simp

theorem flow_nonneg (h : Threshold.BoundaryState β ν) (hij : i ≠ j) {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ flow i j ν n := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [← flow_pair h hij]
  exact (Normal.axis 0).pair_nonneg (signed h).1 (Set.toFinite _) edge_half (edge_local ν i j 0) n

theorem flow_antitone (h : Threshold.BoundaryState β ν) (hij : i ≠ j) {m n : ℕ} (hm : 1 ≤ m)
    (hmn : m ≤ n) : flow i j ν n ≤ flow i j ν m := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hm
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (hm.trans hmn)
  rw [← flow_pair h hij,← flow_pair h hij]
  exact (Normal.axis 0).pair_antitone (signed h).1 (Set.toFinite _) edge_half
    (edge_local ν i j 0) (by omega)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Current
end
