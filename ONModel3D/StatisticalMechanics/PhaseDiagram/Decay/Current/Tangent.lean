module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Current.Power
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Current.Flow
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Current.Ward

/-! The currents along the slab are nearly polynomial in the common height of
the two sources, ward/peak.md (6). A shift along the first axis is a product of
two face-diagonal shifts, each across a gap of the size of the square. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Current

open MeasureTheory ProbabilityTheory
open QuantumFieldTheory.SpinField
open QuantumFieldTheory.SpinField.Critical.Cut (crossing mem_crossing cross current
  continuous_cross continuous_current)
open QFTInfra.LatticeMaximalCorrelation (Normal IsLocalL2 shift translate)

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}
  {T D : ℕ} {e : LatticeBond}

/-- The two face-diagonal normals over the first axis and the axis `c`. -/
def up (c : Fin 3) (hc : 0 ≠ c) : Normal := Normal.diag 0 c hc 1 (Or.inl rfl)
def down (c : Fin 3) (hc : 0 ≠ c) : Normal := Normal.diag 0 c hc (-1) (Or.inr rfl)

theorem up_ht (c : Fin 3) (hc : 0 ≠ c) (x : Site) : (up c hc).ht x = x 0 + x c := by
  simp [up]

theorem down_ht (c : Fin 3) (hc : 0 ≠ c) (x : Site) : (down c hc).ht x = x 0 - x c := by
  simp [down, sub_eq_add_neg]

theorem up_smul (c : Fin 3) (hc : 0 ≠ c) (a : ℕ) :
    (a • (up c hc).v) 0 = a ∧ (a • (up c hc).v) c = a := by
  simp [up, hc, hc.symm]

theorem down_smul (c : Fin 3) (hc : 0 ≠ c) (a : ℕ) :
    (a • (down c hc).v) 0 = a ∧ (a • (down c hc).v) c = -a := by
  simp [down, hc, hc.symm]

/-- Equal steps along both diagonals give twice as many along the first axis. -/
theorem up_down (c : Fin 3) (hc : 0 ≠ c) (a : ℕ) :
    a • (up c hc).v + a • (down c hc).v = axis (2*a) := by
  funext l
  by_cases h0 : l = 0
  · subst l; simp [up, down, axis, hc]; ring
  by_cases h1 : l = c
  · subst l; simp [up, down, axis, h0]
  · simp [up, down, axis, h0, h1]

theorem sq_add_le (hij : i ≠ j) (s : Spin N) : s.val i ^ 2 + s.val j ^ 2 ≤ 1 := by
  have h : ‖s.val‖ ^ 2 = 1 := by
    rw [show ‖s.val‖ = 1 by simp, one_pow]
  rw [EuclideanSpace.norm_sq_eq] at h
  simp only [Real.norm_eq_abs, sq_abs] at h
  refine le_of_le_of_eq ?_ h
  rw [← Finset.sum_pair (f := fun k => s.val k ^ 2) hij]
  exact Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _

theorem abs_coord_le (i : Fin N) (s : Spin N) : |s.val i| ≤ 1 := by
  have h : ‖s.val‖ = 1 := by simp
  exact (PiLp.norm_apply_le s.val i).trans_eq h

theorem mul_le_unit {a b : ℝ} (ha : a ≤ 1) (hb₀ : 0 ≤ b) (hb : b ≤ 1) : a * b ≤ 1 :=
  (mul_le_of_le_one_left hb₀ ha).trans hb

theorem abs_cross_le (x y : Site) (σ : SpinConfiguration N) : |cross i j x y σ| ≤ 1 := by
  unfold cross
  rw [abs_mul]
  exact mul_le_unit (abs_coord_le _ _) (abs_nonneg _) (abs_coord_le _ _)

theorem abs_current_le (hij : i ≠ j) (x y : Site) (σ : SpinConfiguration N) :
    |current i j x y σ| ≤ 1 := by
  have h1 := sq_add_le hij (σ x)
  have h2 := sq_add_le hij (σ y)
  unfold current cross
  rw [← sq_le_one_iff_abs_le_one]
  set a := (σ x).val i
  set b := (σ x).val j
  set c := (σ y).val i
  set d := (σ y).val j
  have h3 : (a*d - c*b)^2 ≤ (a^2+b^2)*(c^2+d^2) := by nlinarith [sq_nonneg (a*c+b*d)]
  exact h3.trans (mul_le_unit h1 (by positivity) h2)

theorem variance_one {F : SpinConfiguration N → ℝ} (hc : Continuous F) (h : ∀ σ, |F σ| ≤ 1) :
    variance F ν.toMeasure ≤ 1 := by
  refine (variance_le_expectation_sq hc.aestronglyMeasurable).trans ?_
  refine (integral_mono ((hc.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _))
    (integrable_const (1:ℝ)) fun σ => ?_).trans (by simp)
  exact (sq_le_one_iff_abs_le_one _).mpr (h σ)

theorem local_of (ν : ProbabilityMeasure (SpinConfiguration N)) {F : SpinConfiguration N → ℝ}
    (hc : Continuous F) {A : Set Site} (hd : DependsOn F A) : IsLocalL2 ν.toMeasure A F :=
  ⟨hc.measurable,hc.memLp_of_hasCompactSupport (.of_compactSpace _),hd⟩

theorem current_local (ν : ProbabilityMeasure (SpinConfiguration N)) (x y : Site) :
    IsLocalL2 ν.toMeasure {x, y} (current i j x y) :=
  local_of ν (continuous_current i j x y) fun σ τ h => by
    simp only [current, cross, h x (by simp), h y (by simp)]

theorem current_mean (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (x y : Site) :
    ∫ σ, current i j x y σ ∂ν.toMeasure = 0 := by
  unfold current
  rw [integral_sub (integrable_of_continuous (continuous_cross i j _ _))
    (integrable_of_continuous (continuous_cross i j _ _)),
    cross_mean h hij, cross_mean h hij, sub_zero]

/-- The one-spin reading of the coordinate `i`. -/
def spot (i : Fin N) (x : Site) (σ : SpinConfiguration N) : ℝ := (σ x).val i

theorem continuous_spot (i : Fin N) (x : Site) : Continuous (spot i x) :=
  (EuclideanSpace.proj i).continuous.comp (continuous_spin N x)

theorem spot_mean (h : Threshold.BoundaryState β ν) (i : Fin N) (x : Site) :
    ∫ σ, spot i x σ ∂ν.toMeasure = 0 := by
  have h := (signed h).2.1.signal_centered i x
  have hN : (0:ℝ) < Real.sqrt N := Real.sqrt_pos.mpr (by exact_mod_cast N.pos)
  change ∫ σ, Real.sqrt N * spot i x σ ∂ν.toMeasure = 0 at h
  rw [integral_const_mul] at h
  exact (mul_eq_zero.mp h).resolve_left hN.ne'

/-- A crossing bond along the slab, by its axis. -/
theorem crossing_side (he : e ∈ crossing (slab T D)) (h0 : e.2 ≠ 0) :
    (-(3*T:ℤ) ≤ e.1 0 ∧ e.1 0 ≤ 3*T) ∧ target e 0 = e.1 0 ∧ target e e.2 = e.1 e.2 + 1 ∧
      (e.1 e.2 = D ∨ e.1 e.2 = -(D:ℤ) - 1) := by
  obtain ⟨x,c⟩ := e
  have h0' : c ≠ 0 := h0
  have ht (l : Fin 3) : target (x,c) l = x l + if l = c then 1 else 0 := by
    simp [target, Pi.single_apply]
  rw [mem_crossing, mem_slab, mem_slab] at he
  simp only [ht] at he ⊢
  fin_cases c
  · exact absurd rfl h0'
  · simp at he ⊢; omega
  · simp at he ⊢; omega

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Current
end
